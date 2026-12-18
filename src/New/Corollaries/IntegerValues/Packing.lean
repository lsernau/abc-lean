import Lib.Polynomial.Homogeneous.Direction
import New.Corollaries.IntegerValues.Main

/-!
# Bounded, bijective and packing polynomials in two variables

This file draws three consequences from the theorem on few values (`hasLandauBound_image` in
`Main`): at the integer points of a sector `S`, if `deg f ≥ 3` or `S` is the plane, `f ∈ ℚ[x, y]`
takes `O(N / √(log N))` values in `[-N, N]` unless it has a section (`IsSection`). A section is a
polynomial path `q` with `f(q(T)) = T` that passes through infinitely many integer points of `S`.

* A polynomial that is bounded below on `ℤ²` takes that few values (`hasLandauBound_of_bddBelow`).
* No polynomial is a bijection `ℤ² → ℤ` (`not_bijOn_intCast`).
* A *packing polynomial*, a bijection from the integer points of a sector onto `ℕ`, has degree two
  (`IsPackingPolynomial.totalDegree_eq_two`). For the quadrant, Lew and Rosenberg
  (Polynomial indexing of integer lattice-points II, 1978) excluded the degrees three and four.

In each case there is no section. Integer points recur periodically on one, so `f` would be
unbounded below in the first case. In the others, `q(f(z))` is an integer point with the same value
as `z` for all `z` in a certain residue class. By injectivity almost all points of the sector in
this class would lie on the curve `q`, and no curve contains so many.
-/

open MvPolynomial Filter Set Topology
open scoped Polynomial

namespace BinaryValues

variable {K : Type*} [Field K] [CharZero K] {F : MvPolynomial (Fin 2) K} {f : Poly}
  {S : Set (ℝ × ℝ)} {q : Fin 2 → ℚ[X]}

/-! ### Integer points of a sector -/

/-- If the integer vector `A` is in the interior of a sector, so is `k A + z` for all large `k`. -/
theorem eventually_nsmul_add_mem (hS : IsPlaneSector S) {A : ℤ × ℤ}
    (hA : toReal A ∈ interior S) (z : ℤ × ℤ) :
    ∀ᶠ k : ℕ in atTop, toReal (k • A + z) ∈ interior S := by
  have limit : Tendsto (fun k : ℕ ↦ toReal A + (k : ℝ)⁻¹ • toReal z) atTop (𝓝 (toReal A)) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (toReal z) |>.const_add _
  filter_upwards [limit.eventually_mem (isOpen_interior.mem_nhds hA), eventually_gt_atTop 0]
    with k mem k_pos
  simpa [toReal, mul_add, k_pos.ne'] using hS.smul_mem_interior mem (Nat.cast_pos.2 k_pos)

/-- The interior of a sector contains a nonzero point of the lattice `M ℤ²`. -/
theorem exists_smul_mem_interior (hS : IsPlaneSector S) {M : ℤ} (hM : 0 < M) :
    ∃ A ≠ (0 : ℤ × ℤ), toReal (M • A) ∈ interior S := by
  -- Take a nonzero rational point of the interior and clear its denominators.
  obtain ⟨⟨x, y⟩, mem, ne_zero⟩ : ∃ q : ℚ × ℚ, ((q.1 : ℝ), (q.2 : ℝ)) ∈ interior S \ {0} :=
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast).exists_mem_open
      (isOpen_interior.sdiff isClosed_singleton)
      ((dense_compl_singleton 0).inter_open_nonempty _ isOpen_interior hS.interior_nonempty)
  obtain ⟨u, v, D, hu, D_pos, hv⟩ : ∃ u v D : ℤ, u = D * x ∧ 0 < D ∧ v = D * y := by
    simpa [eq_comm, mul_comm] using IsLocalization.surj₂ (Submonoid.pos ℤ) ℚ x y
  refine ⟨(u, v), fun zero ↦ ne_zero (by simp_all [D_pos.ne']), ?_⟩
  rify at hu hv
  simpa [toReal, hu, hv, mul_assoc] using hS.smul_mem_interior mem (c := M * D) (by positivity)

/-- A polynomial is zero if it vanishes at all but finitely many of the integer points of a sector
that are congruent to `z₀` modulo `M`. -/
theorem eq_zero_of_eventually_value_eq_zero (hS : IsPlaneSector S) {H : MvPolynomial (Fin 2) K}
    (z₀ : ℤ × ℤ) {M : ℤ} (hM : 0 < M)
    (vanishes : ∀ᶠ z in cofinite, toReal z ∈ S → (∃ w, z = z₀ + M • w) → value H z = 0) :
    H = 0 := by
  -- Moved far enough in an interior direction `M A`, a point `z` of the class becomes a zero of
  -- `H`.
  obtain ⟨A, A_ne, hA⟩ := exists_smul_mem_interior hS hM
  have zero (w) : value H (z₀ + M • w) = 0 := by
    set z := z₀ + M • w
    have inj : (fun k : ℕ ↦ k • M • A + z).Injective :=
      (add_left_injective _).comp (IsAddTorsionFree.nsmul_left_injective (smul_ne_zero hM.ne' A_ne))
    let P := onLine ![(z.1 : K), z.2] ![(M * A.1 : K), M * A.2] H
    have roots : ∀ᶠ k : ℕ in cofinite, P.IsRoot k := by
      filter_upwards [Nat.cofinite_eq_atTop ▸ eventually_nsmul_add_mem hS hA z,
        inj.tendsto_cofinite.eventually vanishes] with k mem vanishes
      simpa [P, eval_onLine, value, add_comm] using
        vanishes (interior_subset mem) ⟨k • A + w, by module⟩
    -- So `H` vanishes on the whole line, and at `z`.
    have line : P = 0 := P.eq_zero_of_infinite_isRoot <| frequently_cofinite_iff_infinite.1
      (Nat.cast_injective.tendsto_cofinite.frequently roots.frequently)
    simpa [P, eval_onLine, value] using congr(($line).eval 0)
  -- The class is a product of two infinite sets.
  refine funext_set (fun i ↦ range fun j : ℤ ↦ ![(z₀.1 : K), z₀.2] i + M * j)
    (fun i ↦ infinite_range_of_injective fun _ _ ↦ by simp [hM.ne']) fun x mem ↦ ?_
  choose j eq using (mem · trivial)
  have x_eq : x = ![(z₀.1 + M * j 0 : K), z₀.2 + M * j 1] := by simp [_root_.funext_iff, ← eq]
  simpa [value, x_eq] using zero (j 0, j 1)

/-! ### Bounded and injective polynomials -/

/-- A polynomial with a section is unbounded below on `ℤ²`. -/
theorem IsSection.not_bddBelow (h : IsSection f S q) : ¬ BddBelow (range (value f)) := by
  -- The section is at integer points at all times `t + M j`, and there `f` takes these values.
  rintro ⟨B, bound⟩
  obtain ⟨t, -, start⟩ := h.frequently_mem.exists
  obtain ⟨M, M_pos, points⟩ := exists_period_pathPoint start
  obtain ⟨j, lt⟩ := exists_int_lt ((B - t) / M)
  obtain ⟨z, hz⟩ := points j
  have le : B ≤ t + M * j := bound ⟨z, h.value_eq hz⟩
  linarith [(lt_div_iff₀' M_pos).1 lt]

/-- **A polynomial bounded below on `ℤ²` takes few values**: `O(N / √(log N))` in `[-N, N]`. -/
theorem hasLandauBound_of_bddBelow (bdd : BddBelow (range (value f))) :
    (range (value f)).HasLandauBound :=
  (hasLandauBound_image .univ (.inr rfl) fun _ h ↦ h.not_bddBelow bdd).mono (by simp)

/-- Let `S` be a sector and `q` a section of `f`, so that `f(q(T)) = T`.
If `q(f(z)) ∈ S` for all but finitely many integer points `z` of `S`, then `f` is not injective on
the integer points of `S`. -/
theorem IsSection.not_injOn (h : IsSection f S q) (hS : IsPlaneSector S)
    (inside : ∀ᶠ z in cofinite, toReal z ∈ S → pathPoint q (value f z) ∈ S) :
    ¬ InjOn (value f) (toReal ⁻¹' S) := by
  -- For `z` in a residue class `q(f(z))` is an integer point with the same value as `z`. So these
  -- `z` would lie on the section, and a polynomial that vanishes on the section would be zero.
  intro inj
  obtain ⟨t, -, z₀, start⟩ := h.frequently_mem.exists
  obtain rfl := h.value_eq start
  obtain ⟨M, M_pos, points⟩ := exists_period_pathPoint_value ⟨z₀, start⟩
  have vanishes (H : Poly) (curve : H.aeval q = 0) : H = 0 := by
    refine eq_zero_of_eventually_value_eq_zero hS z₀ M_pos ?_
    filter_upwards [inside] with z inside mem ⟨w, hw⟩
    obtain ⟨z', hz'⟩ : pathPoint q (value f z) ∈ range toReal := hw ▸ points w
    obtain rfl : z' = z := inj (hz' ▸ inside mem : toReal z' ∈ S) mem (h.value_eq hz')
    simpa [curve] using value_eq_eval hz' H
  -- But `q₀`, `q₁` are not independent in `ℚ[T]`, whose transcendence degree is one.
  have independent : AlgebraicIndependent ℚ q := algebraicIndependent_iff.2 vanishes
  simpa using independent.cardinalMk_le_trdeg

/-- **No polynomial is a bijection `ℤ² → ℤ`.** Being injective it would have no section, and so take
`O(N / √(log N))` values in `[-N, N]`; but `ℤ` has about `2 N` elements there. -/
theorem not_bijOn_intCast (f : Poly) : ¬ BijOn (value f) univ (range (Int.cast : ℤ → ℚ)) := by
  intro bij
  have few := hasLandauBound_image .univ (.inr rfl) fun q h ↦ h.not_injOn .univ (by simp) bij.injOn
  exact few.not_range_natCast_subset (range_subset_iff.2 fun n ↦ bij.surjOn ⟨n, rfl⟩)

/-! ### Packing polynomials -/

/-- A packing polynomial, over a field `K` of characteristic zero such as `ℚ` or `ℝ`: `F` maps the
integer points of the sector `S` bijectively onto `ℕ`. Cantor's `((x + y)² + 3 x + y) / 2` is one
for the quadrant. -/
structure IsPackingPolynomial (F : MvPolynomial (Fin 2) K) (S : Set (ℝ × ℝ)) : Prop where
  isPlaneSector : IsPlaneSector S
  bijOn : BijOn (value F) (toReal ⁻¹' S) (range (Nat.cast : ℕ → K))

namespace IsPackingPolynomial

/-- A packing polynomial has rational coefficients. -/
theorem exists_map_eq (hF : IsPackingPolynomial F S) :
    ∃ f : Poly, map (algebraMap ℚ K) f = F ∧ IsPackingPolynomial f S := by
  -- Apply a `ℚ`-linear `φ : K → ℚ` with `φ 1 = 1` to the coefficients; integer values do not
  -- change.
  obtain ⟨hS, bij⟩ := hF
  obtain ⟨φ, one⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero' K)
  obtain ⟨f, -, projection⟩ := F.exists_eval_eq_dual ℚ φ
  have same (z) (mem : toReal z ∈ S) : value (map (algebraMap ℚ K) f) z = value F z := by
    obtain ⟨n, hn⟩ := bij.mapsTo mem
    have fixed : φ n = n := by simpa [one] using map_nsmul φ n 1
    have projected : value f z = φ (value F z) := by
      rw [value, value, projection]
      congr 3 with i
      fin_cases i <;> simp
    simp [value_map, projected, ← hn, fixed]
  -- So `f` and `F` agree at the integer points of the sector, and hence as polynomials.
  obtain rfl : map (algebraMap ℚ K) f = F :=
    sub_eq_zero.1 <| eq_zero_of_eventually_value_eq_zero hS 0 one_pos <| .of_forall fun z mem _ ↦
      (map_sub ..).trans (sub_eq_zero.2 (same z mem))
  refine ⟨f, rfl, hS, ?_⟩
  simp only [BijOn, MapsTo, InjOn, SurjOn, range_subset_iff, mem_range, mem_image, value_map,
    eq_ratCast] at bij ⊢
  exact_mod_cast bij

section Rational

variable (h : IsPackingPolynomial f S)
include h

theorem value_nonneg {z : ℤ × ℤ} (mem : toReal z ∈ S) : 0 ≤ value f z := by
  obtain ⟨n, hn⟩ := h.bijOn.mapsTo mem
  exact hn ▸ n.cast_nonneg

/-- For a packing polynomial `f` the integer points of `S` with `f < x` are `⌈x⌉₊` in number. -/
theorem ncard_lt (x : ℝ) : {z ∈ toReal ⁻¹' S | value f z < x}.Finite ∧
    {z ∈ toReal ⁻¹' S | value f z < x}.ncard = ⌈x⌉₊ := by
  have below : range Nat.cast ∩ {r : ℚ | r < x} = Nat.cast '' Iio ⌈x⌉₊ := by
    simp [← image_preimage_eq_range_inter, Nat.lt_ceil, Iio]
  have bij : BijOn (value f) {z ∈ toReal ⁻¹' S | value f z < x} (Nat.cast '' Iio ⌈x⌉₊) :=
    below ▸ h.bijOn.inter_mapsTo (mapsTo_preimage _ {r : ℚ | r < x}) inter_subset_right
  refine ⟨bij.finite_iff_finite.2 (toFinite _), ?_⟩
  rw [bij.ncard_eq, ncard_image_of_injective _ Nat.cast_injective, ncard_Iio_nat]

/-- A packing polynomial has no section (`IsSection`): no polynomial path `q` with `f(q(T)) = T`
passes through infinitely many integer points of the sector. -/
theorem not_isSection : ¬ IsSection f S q := by
  -- Only finitely many points of the sector have a value below a given bound. So `f` tends to
  -- infinity along the filter `l` of the integer points far out in the sector.
  intro hq
  let l := cofinite ⊓ 𝓟 (toReal ⁻¹' S)
  have large : Tendsto (value f) l atTop := tendsto_atTop.2 fun x ↦ eventually_inf_principal.2 <|
    (h.ncard_lt x).1.eventually_cofinite_notMem.mono (by simp)
  -- Infinitely many of these points `z` lie on the section, where `q(f(z)) = z` is in the sector.
  have meets : ∃ᶠ z in l, pathPoint q (value f z) ∈ S := by
    rw [frequently_inf_principal, frequently_cofinite_iff_infinite]
    refine .of_image (value f) ((frequently_cofinite_iff_infinite.1 hq.frequently_mem).mono ?_)
    rintro t ⟨mem, z, hz⟩
    obtain rfl : value f z = t := hq.value_eq hz
    exact ⟨z, ⟨by rwa [mem_preimage, hz], mem⟩, rfl⟩
  -- Hence the section ends in the sector, and `q(f(z))` lies in it for almost all `z`.
  have ends : ∀ᶠ t in atTop, pathPoint q t ∈ S :=
    eventually_pathPoint_mem h.isPlaneSector (large.frequently meets)
  exact hq.not_injOn h.isPlaneSector (eventually_inf_principal.1 (large.eventually ends))
    h.bijOn.injOn

/-- For a nonzero integer point `A` of the sector, `f(T A)` (`onLine 0 A f`) has degree at least two
in `T`. In degree one the ray would give a section, and in degree zero `f` would not be injective.
-/
theorem two_le_natDegree_onLine {A : ℤ × ℤ} (A_ne : A ≠ 0) (mem : toReal A ∈ S) :
    2 ≤ (onLine (0 : Fin 2 → ℚ) ![(A.1 : ℚ), A.2] f).natDegree := by
  -- The ray is the path `q(T) = T A`.
  let q (i) : ℚ[X] := ![(A.1 : ℚ), A.2] i • .X
  suffices 2 ≤ (f.aeval q).natDegree by simpa [onLine]
  have inside (t : ℚ) (ht : 0 ≤ t) : pathPoint q t ∈ S := by
    simpa [q, toReal, pathPoint, mul_comm] using
      h.isPlaneSector.smul_mem mem (Rat.cast_nonneg.2 ht)
  obtain ⟨start, stop⟩ : toReal 0 = pathPoint q 0 ∧ toReal A = pathPoint q 1 := by
    simp [q, toReal, pathPoint]
  have not_linear : (f.aeval q).natDegree ≠ 1 := fun linear ↦
    (exists_isSection_of_eventually ⟨0, start⟩ linear (eventually_atTop.2 ⟨0, inside⟩)).elim
      fun _ ↦ h.not_isSection
  have not_constant : (f.aeval q).natDegree ≠ 0 := fun constant ↦ by
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.1 constant
    have same : value f A = value f 0 := by simp [value_eq_eval stop, value_eq_eval start, ← hc]
    exact A_ne (h.bijOn.injOn mem (start ▸ inside 0 le_rfl : toReal 0 ∈ S) same)
  omega

end Rational

/-- **A packing polynomial has total degree two.** With a larger degree it would take
`O(N / √(log N))` values in `[-N, N]`, and miss some natural number. It has degree at least two
already along a ray of the sector. -/
theorem totalDegree_eq_two (hF : IsPackingPolynomial F S) : F.totalDegree = 2 := by
  obtain ⟨f, rfl, h⟩ := hF.exists_map_eq
  rw [f.totalDegree_map_of_injective (algebraMap ℚ K).injective]
  refine le_antisymm (not_lt.1 fun degree ↦ ?_) ?_
  · have few := hasLandauBound_image h.isPlaneSector (.inl degree) fun _ ↦ h.not_isSection
    exact few.not_range_natCast_subset h.bijOn.surjOn
  · obtain ⟨A, A_ne, hA⟩ := exists_smul_mem_interior h.isPlaneSector one_pos
    rw [one_smul] at hA
    exact (h.two_le_natDegree_onLine A_ne (interior_subset hA)).trans (natDegree_onLine_le ..)

end IsPackingPolynomial

end BinaryValues

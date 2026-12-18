import New.Period.SplitPrimes.QuadraticField
import New.Period.Translates.FewLattices.CommonDenominator
import New.Period.Translates.FewLattices.Main

/-!
# Divisibility of degrees passes from one place to the small split places

The Galois Lie algebra at a prime `l` might be much smaller than `[mt, mt]`; this file applies the
count of lattices to limit that. Throughout, the tower is quasi-split with bounded constants
(`IsSmall σ s`), and `y` is defined over a number field. The *lift* `L` is a point
thought of as isogenous to `y` modulo `p` and fixed by a rational torus. The map `w = L.w` of level
structures takes the torus into the normaliser of an envelope `M ⊇ [mt, mt]`; the image contains a
regular element `X` of the Galois Lie algebra and commutes with the centraliser of `X` in `M_ℂ`, at
each place off `p` (`IsAdapted`). A *grading* is a
`ρ` such that `ad ρ` is diagonalisable with integer eigenvalues, its *degrees*. At one place, over a
prime `l ≠ p`, let the derived Galois algebra normalise a subspace `P` of `M_ℂ` that does not
commute with the simple ideal `𝔢`. Main result (`IsAdapted.eventually_le_multipleDegrees`): if a
grading `w ρ` of the torus has degrees in `m ℤ` on `P`, so it has on `𝔢` at the small split places
defined below. For `m = 0`, an element of the torus whose image commutes with `P` has an image that
commutes with `𝔢` there (`eventually_centralizerAt_le`). So for `𝔤_ℂ = 𝔢 = 𝔰𝔩₃` and `P = 𝔰𝔩₂` the
derived Galois algebra lies in no `𝔤𝔩₂` whose centre comes from the torus.

Indeed the conjugates of the projection onto these degrees commute with `exp (i e / l ^ j)`, for a
nilpotent vector `e` like those of `P`, so are bounded in about `l ^ j` lattices. If the claim
failed, the projection would have the two values `1` and `0` on `𝔢` (`HasTwoValues`), and
`FewLattices.Main` would bound that number by a polynomial in `j`. The folders `Denominator.Torus`
and `Denominator.Envelope` use the case `m = 0` to compare places.
-/

open ConjAct Matrix Matrix.GeneralLinearGroup Submodule AbsoluteValue Filter
open scoped Matrix.Norms.Elementwise

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n c m l s : ℕ} [Fact l.Prime] {D : HermitianDatum n} {T : D.CongruenceTower}
    {σ : GrowthScale}
  {y : Fin n → ℝ} {X : D.WeilRestriction} {M : Submodule ℚ (Fin n → ℚ)} {k : IntermediateField ℚ ℂ}
  {v : PadicPlace l} {P : Submodule ℂ (Fin n → ℂ)}

/-! A statement holds *at the small split places* (`smallSplitFilter`) if there is a `t` such that
the following is true for all `r ≥ t` and then all large `Z`. Let `υ = σ.polySameDim Z` be the scale
of polynomials in `Z`. The statement holds at each place `ℂ ≃ ℂ_l` with `l ≤ υ r` at which `ℤ_l`
contains certain numbers, at most `σ.dim t` of degree and logarithmic height at most `υ t`
(`AtSplitPlaces`). Such places exist (the filter is `NeBot`), and two such statements
hold at a common one. A vector or a subspace *has degrees in `m ℤ`* for a grading `ρ` if it lies in
the sum of the eigenspaces of `ad ρ` for the multiples of `m` (`multipleDegrees`). No constant is
made effective here: the proofs take a term of the growth scale `σ` above all data. -/

namespace ToralLift

variable {L : T.ToralLift y}
  (hT : T.IsSmall σ s) {𝔢 : Submodule ℂ (Fin n → ℂ)}
  (ideal : D.IsSimpleIdeal M.complexSpan 𝔢)

include hT ideal

/-- **Too many lattices.** Let the tower satisfy `IsSmall σ s`, let `y` be defined over the number
field `k`, let `M` be an envelope of `[mt, mt]` at `y` (`IsEnvelope`) and `𝔢` a simple ideal of
`M_ℂ`. Let `mark.A` be a matrix made from the torus of the lift `L` (`ToralMark`) that maps the
first component of `𝔤 ⊗ F` to itself (`mark.ς = 1`). Count the lattices of denominator
`n! l ^ (j n)` that keep the Galois conjugates of `mark.A` bounded, up to agreement on `𝔢`. Suppose
that there are at least about `l ^ j / a`, for a fixed `a`: for all `j` and `N`, if there are at
most `N` (`HasFewLattices`) then `l ^ j ≤ N a`. Then at the small split places (`smallSplitFilter`)
the conjugate of `mark.A` by `L.w` does not have the two values `1` and `0` on `𝔢`
(`HasTwoValues`). -/
theorem eventually_not_hasTwoValues (tight : D.IsEnvelope y M) (hy : T.IsDefinedOver k y)
    (mark : L.ToralMark X M) (ς_eq : mark.ς = 1) {a : ℕ} (many : ∀ j N : ℕ,
      mark.HasFewLattices k (n.factorial * (l ^ j) ^ n) N 𝔢 → l ^ j ≤ N * a) :
    ∀ᶠ r in σ.smallSplitFilter, ¬ D.HasTwoValues (D.derivedMumfordTateAlgebra y).complexSpan 𝔢 0
      (toConjAct (r.v.actionAt L.w) • mark.A) := by
  -- The bound `N` in the first case of `hasFewLattices_or_not_hasTwoValues` depends only on the
  -- logarithm of the denominator, about `j n log l`, so is polynomial in `j`; that is too small.
  -- Let `σ t` bound all data.
  obtain ⟨t, h, t_ge⟩ := ((hy.eventually_hasCrudeDenominator hT).and (eventually_ge_atTop (l + a +
    Module.finrank ℚ X.F + (NumberField.discr X.F).natAbs + (L.size + mark.q)))).exists
  -- Take the level that `hasFewLattices_or_not_hasTwoValues` gives, so that every `r` above it is
  -- as large as that theorem asks, and the scale `υ` of the powers of a large `j`.
  refine ⟨t + 20 + 3 * 10 ^ 9, fun r r_ge ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (σ (r + 6022))] with j large
  set υ := σ.polySameDim j
  have j_le : j ≤ υ t := σ.le_polySameDim ..
  -- The data are small in the new scale, as `σ t ≤ σ (r + 6022) ≤ j`.
  have size_le : σ t ≤ υ t := by small
  have point : T.HasCrudeDenominator y σ υ t k := h.of_le rfl le_rfl size_le
  have den : n.factorial * (l ^ j) ^ n ∈ Set.Ioc 0 (2 ^ υ (t + 20)) :=
    ⟨by positivity [NeZero.pos l], by small [point.1.sizeLE_dim.dim_le, show l ≤ υ t by small]⟩
  -- The degree and discriminant of `F`, the size of `L` and `mark.q` are even at most `t`.
  have small : mark.IsSmall σ υ (t + 20) k :=
    ⟨point.mono le_self_add, ⟨by small, by small⟩, by small, by small⟩
  have slow : υ (r + 6002) ≤ 2 ^ j := h.1.dimAbsorbs_ack_four.polySameDim_le_two_pow large
  -- The second case of `hasFewLattices_or_not_hasTwoValues` is the claim. In the first case, at
  -- most `υ (r + 6000)` lattices would bound `l ^ j` by a polynomial in `j`.
  refine (mark.hasFewLattices_or_not_hasTwoValues small tight den ideal (ς_eq ▸ fun _ ↦ id)
    Size.zero_mem_smallPolyRoots (by omega)).resolve_left fun few ↦ ?_
  exact lt_irrefl (l ^ j) <| calc
    l ^ j ≤ υ (r + 6000) * a := many j _ few
    _ ≤ υ (r + 6001) := by small
    _ < υ (r + 6002) := υ.strictMono (by omega)
    _ ≤ 2 ^ j := slow
    _ ≤ l ^ j := Nat.pow_le_pow_left (Fact.out : l.Prime).two_le j

omit ideal in
variable (l L) in
/-- The splitting field of the rational torus that fixes the point `L` has a quadratic extension by
an imaginary quadratic field in which `l` splits (`SplitQuadratic`). -/
theorem exists_splitQuadratic :
    ∃ Y : PadicPlace.SplitQuadratic (D.splittingField L.𝔷) l, NumberField Y.K := by
  -- At a level above `s`, the size and `l` all data are small. So the splitting field is small, and
  -- has a quadratic extension in which `l` splits. The scale `σ` also serves as `τ`.
  let t := s + L.size + l
  have field : (D.splittingField L.𝔷).IsSmallNumberField σ (t + 41) :=
    L.isSmallNumberField_splittingField ⟨hT.mono (by omega), rfl⟩ (by small : L.size ≤ σ t)
  have l_le : l ≤ σ (t + 41) := by small
  obtain ⟨Y, -, small⟩ := PadicPlace.exists_splitQuadratic field
    L.isTorusAt.splittingField_le_cmNumbers ⟨NeZero.pos l, σ.le_two_pow_of_le l_le⟩
    (l.card_divisors_le_self.trans l_le)
  exact ⟨Y, small.numberField⟩

/-! From here on the place `v` lies over a prime `l ≠ p` (`l_ne`), and `ρ` is a grading in the
torus (`mem`, `graded`). As before `𝔢` is a simple ideal of `M_ℂ` (`ideal`), and `w = L.w`. -/

variable (l_ne : l ≠ L.p) {ρ : Fin n → ℂ} (mem : ρ ∈ L.𝔷.complexSpan)
  (graded : D.IsBoundedGrading c ρ)
include l_ne mem graded

/-- **One nilpotent vector with degrees in `m ℤ` forces them on the ideal.** Let the tower satisfy
`IsSmall σ s`, let the lift `L` be adapted to the envelope `M` (`IsAdapted`), let `𝔢` be
a simple ideal of `M_ℂ`, `ρ` a grading in the torus and `w = L.w`. Let `e ∈ M_ℂ` lie in the sum of
the eigenspaces for `m ℤ` of each Galois conjugate `u w ρ` at the place `v`, and let `⁅h, e⁆ = e`
for some `h`, so that `e` is nilpotent. Let `e` not commute with `𝔢`, have norm one at `v`, and be
defined over the completion of the splitting field of the torus. Then the eigenvalues of `ad (w ρ)`
on `𝔢` lie in `m ℤ` at the small split places (`smallSplitFilter`). -/
theorem IsAdapted.eventually_le_multipleDegrees_of_lie_eq (adapted : L.IsAdapted M)
    (hy : T.IsDefinedOver k y) {e h} (in_M : e ∈ M.complexSpan)
    (free : ∀ u ∈ T.galoisImage k y, e ∈ D.multipleDegrees m ((v.actionAt (u * L.w)).1 *ᵥ ρ))
    (lie_eq : ⁅h, e⁆ = e) (moves : e ∉ 𝔢.centralizer) (norm_eq : v.abs.supNorm e = 1)
    (fixed : ∀ ψ, v.Carries (D.splittingField L.𝔷) v ψ → ψ ∘ e = e) :
    ∀ᶠ r in σ.smallSplitFilter, 𝔢 ≤ D.multipleDegrees m (L.transport r.v ρ) := by
  -- The conjugates of the projection onto these degrees commute with `exp (b e)`, so stay bounded
  -- in the lattices `exp (-i e / l ^ j) 𝔤_ℤ`, of which `l ^ j / l ^ a` differ on `𝔢`. That is too
  -- many for a projection with two values on `𝔢`.
  have prime : l.Prime := Fact.out
  obtain ⟨Y, _⟩ := L.exists_splitQuadratic l hT
  -- The part of `e` in `𝔢` is not zero, so its norm is at least `|l| ^ a` times that of `h`.
  let size (x) := v.abs.supNorm (D.proj 𝔢 *ᵥ x)
  have ne_zero : D.proj 𝔢 *ᵥ e ≠ 0 :=
    mt (ideal.mem_centralizer_of_proj_eq_zero (ideal.normalizes in_M)) moves
  obtain ⟨a, ratio⟩ : ∃ a : ℕ, v.abs l ^ a * size h ≤ size e :=
    have powers := tendsto_pow_atTop_nhds_zero_of_lt_one (v.abs.nonneg l)
      v.isPadic_abs.apply_prime_lt_one
    ((powers.mul_const _).eventually_le_const (by simpa using supNorm_pos ne_zero)).exists
  -- Let `q` clear the denominators of `M` and of the conjugates of the projection.
  obtain ⟨q, -, dvd, common⟩ := L.exists_dvd_isCommonDenominator
    (d := n + 1 + c) (by omega) (D.proj M).den_pos
  obtain ⟨mark, -, marks : mark.MarksDegrees m ρ⟩ :=
    common.exists_marksDegrees Y.le m mem (graded.mono le_add_self) dvd
  have standard : mark.IsBoundedIn k 1 1 := marks.standard k
  -- The exponentials of multiples of `e` commute with them, as `e` lies in each subalgebra.
  have commute (b b' : ℂ) (u) (hu : u ∈ T.galoisImage k y) :
      Commute (D.expAdUnit (b • b' • e)).1 (toConjAct (v.actionAt (u * L.w)) • mark.A) := by
    rw [marks.A_eq, D.conj_proj_degrees (actionAt_mem_autGroup _ _), smul_smul]
    exact D.commute_expAdUnit_proj
      (D.isSubalgebra_degrees (fun _ hi _ ↦ dvd_add hi) _ (smul_mem _ _ (free u hu)))
  suffices many : ∀ j N : ℕ,
      mark.HasFewLattices k (n.factorial * (l ^ j) ^ n) N 𝔢 → l ^ j ≤ N * l ^ a by
    -- Then the projection does not have the two values `1` and `0` on `𝔢` at the small
    -- split places. But a degree outside `m ℤ` on `𝔢` would give both.
    filter_upwards [σ.eventually_ne_smallSplitFilter L.p,
      eventually_not_hasTwoValues hT ideal adapted.toIsEnvelope hy mark marks.ς_eq many]
      with r off not_both
    rw [marks.A_eq] at not_both
    exact by_contra fun other ↦
      not_both (adapted.hasTwoValues_proj hT hy off ideal mem graded other)
  -- The vector `e / B` is a pole of order `B = l ^ j`, and few lattices allow only small poles.
  -- Each clause follows from the fact stated for `e` by moving the scalar `1 / B` out.
  intro j N few
  let B := l ^ j
  have B_ne : B ≠ 0 := pow_ne_zero j prime.ne_zero
  have pole : mark.HasPoleAt k B 1 𝔢 (l ^ a) (Y.K ⊓ Complex.totallyReal) v ((B : ℂ)⁻¹ • e) h :=
    { e_mem := smul_mem _ _ in_M
      lie_eq := by rw [lie_smul, lie_eq]
      comp_eq ψ carries := by
        have : ψ ∘ e = e := fixed ψ (Y.carries_base dvd_rfl carries)
        simpa [funext_iff, B_ne]
      e_le := by simp [supNorm_smul, norm_eq]
      ne_zero := by simpa [mulVec_smul, B_ne] using ne_zero
      ratio := by simpa [mulVec_smul, supNorm_smul, B_ne] using ratio
      isBoundedBlock i _ _ carries := by
        -- The map `exp (i e / B)` commutes with the conjugates, so keeps them bounded.
        simpa [conjMaps] using standard.isBoundedBlock_map (commute i _) carries }
  have only {r} [hr : Fact r.Prime] (dvd : r ∣ l ^ j) : l = r :=
    (Nat.prime_eq_prime_of_dvd_pow hr.out prime dvd).symm
  -- Start from the standard lattice, in which the projection is bounded. The pole lies at the
  -- place `v` over `l`, the one prime that divides `B`.
  rw [← one_mul (n.factorial * _)] at few
  have near (r) [Fact r.Prime] (dvd : r ∣ B) : ∃ (w : PadicPlace r) (e h : _),
      mark.HasPoleAt k B 1 𝔢 (l ^ a) (Y.K ⊓ Complex.totallyReal) w e h := by
    obtain rfl := only dvd
    exact ⟨v, _, _, pole⟩
  exact few.le_of_hasPoleAt standard
    adapted.isSemisimpleSubalgebra_complexSpan ideal (not_dvd := mt only l_ne)
    (pos := pow_pos prime.pos a) (le := le_rfl) (fixes := by simp [marks.ς_eq]) near

end ToralLift

namespace ToralLift.IsAdapted

variable {L : T.ToralLift y}
  (adapted : L.IsAdapted M) (hT : T.IsSmall σ s) (hy : T.IsDefinedOver k y)
  {𝔢 : Submodule ℂ (Fin n → ℂ)} (ideal : D.IsSimpleIdeal M.complexSpan 𝔢) (l_ne : l ≠ L.p)
  (normal : T.derivedGaloisLieAlgebra v y ≤ P.normalizer) (moves : ¬ P ≤ 𝔢.centralizer)
  (P_le : P ≤ M.complexSpan) {ρ : Fin n → ℂ} (mem : ρ ∈ L.𝔷.complexSpan)
include adapted hT hy ideal l_ne normal moves P_le mem

/-- **Degrees pass from a Galois module at one place to an ideal at the split places.** Let the
tower satisfy `IsSmall σ s`, let the lift `L` be adapted to the envelope `M`
(`IsAdapted`), let `ρ` be a grading in its torus, `v` a place over `l ≠ p`, and `w = L.w`. At `v`
let the derived Galois algebra normalise a subspace `P ≤ M_ℂ` that does not commute with the simple
ideal `𝔢`, and let the degrees of `w ρ` on `P` be multiples of `m`. Then so are those on `𝔢` at the
small split places (`smallSplitFilter`). -/
theorem eventually_le_multipleDegrees (graded : D.IsBoundedGrading c ρ)
    (degrees : P ≤ D.multipleDegrees m (L.transport v ρ)) :
    ∀ᶠ r in σ.smallSplitFilter, 𝔢 ≤ D.multipleDegrees m (L.transport r.v ρ) := by
  -- Over a larger field `K` the Galois image keeps `P`, which so has such degrees for all
  -- conjugates.
  have stable : T.galoisLieAlgebraAt v y ≤ P.normalizer :=
    (adapted.galoisLieAlgebraAt_le_sup hT hy).trans (sup_centralizer_le_normalizer normal P_le)
  obtain ⟨K, K_ge : k ≤ K, _, deep : T.galoisImage K y ≤ T.K.level (l ^ 2)⟩ :=
    hT.exists_galoisImage_le hy (NeZero.pos (l ^ 2))
  let C := ⨅ u ∈ T.galoisImage K y, D.multipleDegrees m ((v.actionAt (u * L.w)).1 *ᵥ ρ)
  have free : P ≤ C := by
    refine le_iInf₂ fun u hu e he ↦ ?_
    -- Being `1` modulo `l²`, the element `u⁻¹` acts as a polynomial in its logarithm.
    have back : (v.actionAt u⁻¹).1 *ᵥ e ∈ P := mulVec_mem_of_mem_adjoin_singleton
      (actionAt_mem_adjoin v (inv_mem (deep hu)))
        (stable (logAt_mem_galoisLieAlgebraAt (inv_mem hu))) e he
    simpa [-coe_units_inv] using
      (D.map_degrees (actionAt_mem_autGroup v u)).le (mem_map_of_mem (degrees back))
  -- Some `x ∈ P` of a degree `j ≠ 0` for a grading `h = w η` moves `𝔢`. It lies in a space `V` that
  -- the isometries over the splitting field keep.
  obtain ⟨h, toral, j, ne, x, ⟨hx, degree⟩, x_moves⟩ :=
    adapted.exists_mem_degreePart hT hy l_ne ideal normal moves P_le
  obtain ⟨η, hη, rfl⟩ := D.exists_mem_cocharacters (actionAt_mem_autGroup v L.w) toral
  set h := L.transport v η
  let V := M.complexSpan ⊓ C ⊓ D.degreePart h j
  have V_moves : ¬ V ≤ 𝔢.centralizer := fun kills ↦ x_moves (kills ⟨⟨P_le hx, free hx⟩, degree⟩)
  have keeps (ψ) (carries : v.Carries (D.splittingField L.𝔷) v ψ) (a) : a ∈ V → ψ ∘ a ∈ V := by
    simp only [V, C, mem_inf, Submodule.mem_iInf]
    rintro ⟨⟨in_M, multiples⟩, degree⟩
    exact ⟨⟨ringEquiv_comp_mem_complexSpan in_M ψ, fun u hu ↦
      comp_mem_degrees_actionAt carries (graded.mem_cocharacters mem) (multiples u hu)⟩,
      comp_mem_degrees_actionAt carries hη degree⟩
  -- The last theorem applies to a vector `e` of `V` that they fix.
  obtain ⟨e, ⟨⟨in_M, in_C : e ∈ C⟩, e_degree⟩, e_moves, norm_eq, fixed⟩ :=
    v.exists_supNorm_eq_one V_moves
  have lie_eq : ⁅(j : ℂ)⁻¹ • h, e⁆ = e := by simp [D.mem_degreePart.1 e_degree, smul_smul, ne]
  exact adapted.eventually_le_multipleDegrees_of_lie_eq hT ideal l_ne mem graded (hy.mono K_ge) in_M
    (by simpa only [C, Submodule.mem_iInf] using in_C) lie_eq e_moves norm_eq
    fun ψ carries ↦ fixed ψ (keeps ψ carries)

omit mem in
/-- **The part of the torus that commutes with a Galois module at one place commutes with the ideal
at many places.** Let the tower satisfy `IsSmall σ s`, and let the lift `L` be adapted
to `M`. At a place `v` off `p` let the derived Galois algebra normalise a subspace `P ≤ M_ℂ` that
does not commute with the simple ideal `𝔢`. The elements of the torus whose images at `v` commute
with `P` (`centralizerAt`) have images that commute with `𝔢` at the places over small primes `r` at
which certain numbers lie in `ℤ_r` (`smallSplitFilter`). -/
theorem eventually_centralizerAt_le :
    ∀ᶠ r in σ.smallSplitFilter, L.centralizerAt v P ≤ L.centralizerAt r.v 𝔢 := by
  -- They act by polynomials in one grading `η`, which acts by a polynomial in one of them, `b`.
  have torus := L.isTorusAt
  obtain ⟨η, graded, ⟨b, hb, polynomial⟩, generates⟩ :=
    D.isKilling.exists_forall_ad_mem_adjoin (U := L.centralizerAt v P)
      (fun _ ha _ hb ↦ torus.lie_eq_zero ha.1 hb.1) fun a ha ↦ torus.isSemisimple a ha.1
  -- So `η` is one of them, and the last theorem applies to `η` and `m = 0`.
  have η_mem : η ∈ L.centralizerAt v P := L.polynomialsIn_le_centralizerAt hb polynomial
  filter_upwards [adapted.eventually_le_multipleDegrees hT hy ideal l_ne normal moves P_le η_mem.1
    graded (D.le_multipleDegrees_zero.2 η_mem.2)] with r zero_at_r a ha
  -- At the place `r` the image of `η` commutes with `𝔢`, hence so do those of the polynomials in
  -- `η`.
  have η_mem' : η ∈ L.centralizerAt r.v 𝔢 := ⟨η_mem.1, D.le_multipleDegrees_zero.1 zero_at_r⟩
  exact L.polynomialsIn_le_centralizerAt η_mem' (generates ha)

end ToralLift.IsAdapted

end HermitianDatum.CongruenceTower


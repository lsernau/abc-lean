import Lib.Ramification.Log.Basic

/-!
# Lagrange resolvents

This file splits an element of an abelian extension of exponent `p` into a sum of `p`-th roots, as
in Kummer theory. A group `G` acts on a field `L` of characteristic zero that is algebraic over the
fixed field; the *mean* of an element is the average of its conjugates. A *resolvent* of `x` is a
`y` such that `y ^ p` is invariant and `x / y` has mean one (`IsResolvent`). This definition
mentions no characters, so a larger group that normalises `G` maps resolvents to resolvents
(`IsResolvent.smul`).

Let `L` contain the `p`-th roots of unity, let `G` fix them, and let `G` act on the conjugates of
`x` through an abelian group of exponent dividing `p`. Then `x` has finitely many resolvents and is
their sum (`exists_sum_eq_of_commutator_le`). Indeed, `x` is the sum of its components in the
eigenspaces of `G`, and the nonzero ones are the resolvents (`isResolvent_iff_of_sum_eq`). The
result is used in `New.Period.IntegralModel.Frobenius.MaximalDifferent`.
-/

open Finset

namespace MulAction

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] [CharZero L]
  [Algebra.IsIntegral (FixedPoints.subfield G L) L] {p : ℕ} {x y z : L}

variable (G p x y) in
/-- The element `y` is a nonzero Lagrange resolvent of `x`: its `p`-th power is invariant, and the
average of the conjugates of `x / y` is one. If `G` fixes the `p`-th roots of unity, this says that
`y ≠ 0` is an eigenvector for a character `χ` of order dividing `p`, and is the average of the
`χ(g)⁻¹ g x`. -/
structure IsResolvent : Prop where
  /-- The power `y ^ p` is invariant, so the group multiplies `y` by `p`-th roots of unity. -/
  pow_mem : y ^ p ∈ FixedPoints.subfield G L
  /-- The average of the `g x / g y = χ(g)⁻¹ g x / y` is one. -/
  mean_div : mean G L (x / y) = 1

theorem IsResolvent.ne_zero (hy : IsResolvent G p x y) : y ≠ 0 :=
  fun zero ↦ by simpa [zero] using hy.mean_div

/-- Two resolvents of `x` whose quotient is invariant, so that they belong to the same character,
are equal. -/
theorem IsResolvent.eq (hy : IsResolvent G p x y) (hz : IsResolvent G p x z)
    (fixed : y / z ∈ FixedPoints.subfield G L) : y = z := eq_of_div_eq_one <| by
  rw [← hz.mean_div, ← div_mul_div_cancel₀ (a := x) hy.ne_zero, mul_comm, mean_mul fixed,
    hy.mean_div, mul_one]

/-- If `y` is a resolvent of `x` for a normal subgroup `H` of `G`, then `g • y` is a resolvent of
`g • x` for `H`, for every `g ∈ G`. -/
theorem IsResolvent.smul {H : Subgroup G} [H.Normal] (hy : IsResolvent H p x y) (g : G) :
    IsResolvent H p (g • x) (g • y) where
  pow_mem := smul_pow' g y p ▸ smul_mem_fixedPoints_of_normal g hy.pow_mem
  mean_div := by rw [← smul_div₀', ← smul_mean_of_normal, hy.mean_div, smul_one]

omit [CharZero L] in
/-- The characters of a finite abelian group `A` of exponent dividing `p` span the functions on
`A`, if `L` contains the `p`-th roots of unity: they are independent and as many as the elements. -/
theorem exists_sum_smul_monoidHom_eq [NeZero p] [HasEnoughRootsOfUnity L p] {A : Type*}
    [CommGroup A] [Fintype A] [Fintype (A →* L)] (killed : ∀ a : A, a ^ p = 1) (u : A → L) :
    ∃ e : (A →* L) → L, ∑ χ, e χ • ⇑χ = u := by
  have := HasEnoughRootsOfUnity.of_dvd L (Monoid.exponent_dvd_of_forall_pow_eq_one killed)
  have card : Nat.card (A →* L) = Nat.card A :=
    (Nat.card_congr MonoidHom.toHomUnitsMulEquiv.toEquiv).trans
      (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A L)
  have span := (linearIndependent_monoidHom A L).span_eq_top_of_card_eq_finrank'
    (by simpa using card)
  exact (Submodule.mem_span_range_iff_exists_fun L).1 (span ▸ Submodule.mem_top)

variable (roots : ∀ (g : G) (ζ : L), ζ ^ p = 1 → g • ζ = ζ)
include roots

/-- If the group fixes the `p`-th roots of unity, a resolvent is determined by its `p`-th power. -/
theorem IsResolvent.eq_of_pow_eq (hy : IsResolvent G p x y) (hz : IsResolvent G p x z)
    (eq : y ^ p = z ^ p) : y = z :=
  hy.eq hz (roots · _ (by simp [div_pow, eq, hz.ne_zero]))

/-- Let the group fix the `p`-th roots of unity and `y ^ p`, so that `y` is an eigenvector. If its
mean is not zero, then the group fixes `y`. -/
theorem mem_fixedPoints_of_mean_ne_zero (power : y ^ p ∈ FixedPoints.subfield G L)
    (ne : mean G L y ≠ 0) : y ∈ FixedPoints.subfield G L := fun g ↦ by
  -- The element `g` multiplies `y`, hence its mean, by a root of unity `ζ`.
  have y_ne : y ≠ 0 := ne_zero_of_map ne
  let ζ := g • y / y
  have root : ζ ^ p = 1 := by simp [ζ, div_pow, ← smul_pow', power g, y_ne]
  have same : ζ * mean G L y = mean G L y := by
    rw [← mean_mul (roots · ζ root), div_mul_cancel₀ _ y_ne, mean_smul]
  exact eq_of_div_eq_one ((mul_eq_right₀ ne).1 same)

/-- **A sum of eigenvectors for distinct characters consists of the resolvents.** Let the group fix
the `p`-th roots of unity. Let `x` be the sum of finitely many `e i` whose `p`-th powers are
invariant, and let no nonzero quotient `e i / e j` with `i ≠ j` be invariant. Then the resolvents of
`x` are the nonzero `e i`. -/
theorem isResolvent_iff_of_sum_eq {ι : Type*} [Fintype ι] {e : ι → L} (total : ∑ i, e i = x)
    (power : ∀ i, e i ^ p ∈ FixedPoints.subfield G L)
    (distinct : ∀ {i j}, e i / e j ≠ 0 → e i / e j ∈ FixedPoints.subfield G L → i = j) :
    IsResolvent G p x y ↔ ∃ i, e i ≠ 0 ∧ e i = y := by
  -- A quotient of eigenvectors is fixed or has the mean zero. So in the mean of `x / e i` only the
  -- term of `i` is left.
  have fixed {i y} (hy : y ^ p ∈ FixedPoints.subfield G L) :
      mean G L (e i / y) ≠ 0 → e i / y ∈ FixedPoints.subfield G L :=
    mem_fixedPoints_of_mean_ne_zero roots (div_pow (e i) y p ▸ div_mem (power i) hy)
  have orthogonal {i j} (ne : mean G L (e i / e j) ≠ 0) : i = j :=
    distinct (ne_zero_of_map ne) (fixed (power j) ne)
  have resolvent {i} (ne : e i ≠ 0) : IsResolvent G p x (e i) := .mk (power i) <| by
    rw [← total, sum_div, map_sum, Fintype.sum_eq_single i fun _ ↦ not_imp_comm.1 orthogonal,
      div_self ne, mean_eq_self (one_mem _)]
  refine ⟨fun hy ↦ ?_, fun ⟨_, ne, eq⟩ ↦ eq ▸ resolvent ne⟩
  -- Conversely, for a resolvent `y` some `e i / y` has a nonzero mean, as the sum has the mean one.
  obtain ⟨i, -, ne : mean G L (e i / y) ≠ 0⟩ := exists_ne_zero_of_sum_ne_zero (s := univ)
    (by simpa [← total, sum_div] using hy.mean_div.trans_ne one_ne_zero)
  have e_ne : e i ≠ 0 := fun zero ↦ ne (by simp [zero])
  exact ⟨i, e_ne, (resolvent e_ne).eq hy (fixed hy.pow_mem ne)⟩

/-- The decomposition into Lagrange resolvents. Let `L` contain the `p`-th roots of unity, let the
group fix them, and let all commutators and all `p`-th powers in the group fix `x`. Then the
resolvents of `x` (`IsResolvent`) form a finite set with sum `x`. -/
theorem exists_sum_eq_of_commutator_le [NeZero p] [HasEnoughRootsOfUnity L p]
    (abelian : commutator G ≤ stabilizer G x) (exponent : ∀ g : G, g ^ p • x = x) :
    ∃ E : Finset L, ∑ y ∈ E, y = x ∧ ∀ {y}, y ∈ E ↔ IsResolvent G p x y := by
  -- The conjugates `u a` of `x` are indexed by a finite abelian group `A` of exponent dividing
  -- `p`. Write `u = ∑ e χ χ` as a combination of its characters.
  classical
  have := Subgroup.Normal.of_commutator_le G abelian
  let A := G ⧸ stabilizer G x
  let u : A → L := ofQuotientStabilizer G x
  let : CommGroup A := ⟨(Subgroup.Normal.quotient_commutative_iff_commutator_le.2 abelian).1.1⟩
  have : (stabilizer G x).FiniteIndex := finite_orbit_iff.1 (finite_orbit_of_isIntegral G x)
  have killed (a : A) : a ^ p = 1 :=
    a.induction_on fun g ↦ (QuotientGroup.eq_one_iff _).2 (exponent g)
  have free := linearIndependent_monoidHom A L
  have := Fintype.ofFinite A
  have := free.finite
  have := Fintype.ofFinite (A →* L)
  obtain ⟨e, expand⟩ : ∃ e : (A →* L) → L, ∑ χ, e χ • ⇑χ = u :=
    exists_sum_smul_monoidHom_eq killed u
  -- Compare coefficients in `g u(a) = u(g a)`: the `e χ` are eigenvectors, with the sum `u(1) = x`.
  have root (χ : A →* L) (a) : χ a ^ p = 1 := by rw [← map_pow, killed, map_one]
  have eigen (g : G) : ∀ χ, g • e χ = e χ * χ g := by
    suffices ∑ χ, (g • e χ) • ⇑χ = ∑ χ, (e χ * χ g) • ⇑χ from
      Fintype.linearIndependent_iffₛ.1 free _ _ this
    ext a
    have moved : g • u a = u (g * a) := (ofQuotientStabilizer_smul G x g a).symm
    -- The values `χ a` are roots of unity, so fixed by `g`.
    simpa [← expand, smul_sum, roots _ _ (root ..), mul_assoc] using moved
  have total : ∑ χ, e χ = x := by simpa using (congrFun expand 1).trans (one_smul G x)
  have power (χ) : e χ ^ p ∈ FixedPoints.subfield G L := fun g ↦ by simp [eigen, mul_pow, root]
  -- The group multiplies `e χ / e χ'` by `χ / χ'`. So the nonzero `e χ` are the resolvents, and
  -- they are distinct.
  have distinct {χ χ'} (ne : e χ / e χ' ≠ 0) (fixed : e χ / e χ' ∈ FixedPoints.subfield G L) :
      χ = χ' := by
    ext g
    have same : e χ / e χ' * (χ g / χ' g) = e χ / e χ' := by
      rw [← mul_div_mul_comm, ← eigen, ← eigen, ← smul_div₀', fixed g]
    exact eq_of_div_eq_one ((mul_eq_left₀ ne).1 same)
  refine ⟨image e {χ | e χ ≠ 0}, ?_, by simp [isResolvent_iff_of_sum_eq roots total power distinct]⟩
  rw [sum_image, sum_filter_ne_zero, total]
  intro χ hχ χ' _ eq
  apply distinct <;> simp [← eq, (mem_filter.1 hχ).2]

end MulAction

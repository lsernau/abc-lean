import Lib.Elimination.ComplexPoints.Discriminant

/-!
# Jung's method

This file straightens finitely many algebraic functions `ξ` on affine space over `ℤ` near an
algebraic point, at almost all primes, by one of few algebraic changes of coordinates of bounded
degree and height. It stands in for an effective resolution of singularities: along a monomial curve
in the new coordinates, the `ξ i` and their differences are powers of the parameter times units. Of
the curve only its ring of germs matters (`IsRingOfGerms`), in which they are to be units
(`Resolves`).

Main result, `exists_forall_resolves`. Off a discriminant `h = 0` the `ξ i` are unramified and their
differences are units, so it is enough to make `h` a unit. Project along the first coordinate `t₀`,
and resolve the roots of `h (·, t)` by induction. The new coordinate is `t₀ - ρ` for the root `ρ`
whose value is nearest to that of `t₀` at the prime. Then each factor `t₀ - a = (ρ - a) + (t₀ - ρ)`
of `h` is a sum of units without cancellation.

Reference: Jung, J. reine angew. Math. 133, 1908.
-/

open Set Size IntermediateField MvPolynomial
open scoped Polynomial Pointwise

namespace Ramification

variable {n s : ℕ} {σ : GrowthScale} {W : ValuationSubring ℂ} {φ : ℂ → ℂ} {Θ : Set ℂ}

/-- Let `n + 2 ≤ σ s`. On the line over `t`, an integer polynomial `h` of size at most `σ s` is a
product of linear factors. So for a set `Φ` of at most `σ (s + 1)` small roots over `t`, zero among
them, the value `h (t₀, t)` and the coordinates `t₀` and `t` are products of members `a` of `Φ` and
differences `t₀ - a`. -/
theorem exists_insert_aeval_subset_closure {h : MvPolynomial (Fin (n + 1)) ℤ}
    (small : PolySizeLE (σ s) h) (hn : n + 2 ≤ σ s) (t₀ : ℂ) (t : Fin n → ℂ) :
    ∃ Φ : Finset ℂ, 0 ∈ Φ ∧ Φ.card ≤ σ (s + 1) ∧ ↑Φ ⊆ smallPolyRoots (σ (s + 1)) (range t) ∧
      insert (aeval (Fin.cons t₀ t) h) (range (Fin.cons t₀ t)) ⊆
        Submonoid.closure (↑Φ ∪ (t₀ - ·) '' Φ) := by
  -- Take zero, the leading coefficient and the roots of `P = h (X, t)`, and the `t i`.
  classical
  let P : ℂ[X] := aeval (Fin.cons .X (Polynomial.C ∘ t)) h
  have P_small : P ∈ smallPolyValues (σ s) (insert .X (Polynomial.C '' range t)) :=
    map_mem_smallPolyValues _ (by simp [mapsTo_range_iff, Fin.forall_fin_succ])
      (mem_smallPolyValues_range_X.2 small)
  let Φ := {0, P.leadingCoeff} ∪ P.roots.toFinset ∪ Finset.univ.image t
  have few : Φ.card ≤ σ (s + 1) := by
    grw [Finset.card_union_le, Finset.card_union_le, Finset.card_le_two, Finset.card_image_le,
      Finset.card_fin, Multiset.toFinset_card_le, P.card_roots',
      natDegree_le_of_mem_smallPolyValues P_small]
    linarith [GrowthScale.add_le hn le_rfl]
  have roots : ↑Φ ⊆ smallPolyRoots (σ (s + 1)) (range t) := by
    simp only [Φ, Finset.coe_union, union_subset_iff, Finset.coe_pair, pair_subset_iff]
    exact ⟨⟨⟨zero_mem_smallPolyRoots,
      mem_smallPolyRoots_of_mem_smallPolyValues (polynomial_coeff_mem_smallPolyValues P_small _)⟩,
      fun a ha ↦ ⟨P, by small, by simpa using ha⟩⟩,
      fun a ha ↦ mem_smallPolyRoots_of_mem (by simpa using ha)⟩
  have value : aeval (Fin.cons t₀ t) h = P.eval t₀ := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_aeval, Fin.comp_cons]
    simp [Function.comp_def]
  refine ⟨Φ, by simp [Φ], few, roots, insert_subset ?_
    (.trans (by simp [Φ, insert_subset_iff, range_subset_iff]) Submonoid.subset_closure)⟩
  rw [value, (IsAlgClosed.splits P).eval_eq_prod_roots]
  refine mul_mem (Submonoid.subset_closure (by simp [Φ])) (multiset_prod_mem _
    (Multiset.forall_mem_map_iff.2 fun a root ↦ Submonoid.subset_closure (.inr ⟨a, ?_, rfl⟩)))
  simp [Φ, root, -Polynomial.mem_roots']

/-- **A new coordinate keeps a change of coordinates small.** Let `v` and `t`, each of `n ≤ σ.dim s`
coordinates, satisfy equations over each other of degree and logarithmic height at most `σ s`, where
`σ` grows fast, and let `ρ` satisfy one over `t`. Then `(t₀ - ρ, v)` and `(t₀, t)` satisfy equations
over each other with the bound `σ (s + 21)`; the shift pays for eliminating `t` and for a sum. -/
theorem cons_mem_smallPolyRoots (hn : n ≤ σ.dim s) {v t : Fin n → ℂ} {t₀ ρ : ℂ}
    (root : ρ ∈ smallPolyRoots (σ s) (range t))
    (change : range v ⊆ smallPolyRoots (σ s) (range t) ∧ range t ⊆ smallPolyRoots (σ s) (range v)) :
    range (Fin.cons (t₀ - ρ) v) ⊆ smallPolyRoots (σ (s + 21)) (range (Fin.cons t₀ t)) ∧
      range (Fin.cons t₀ t) ⊆ smallPolyRoots (σ (s + 21)) (range (Fin.cons (t₀ - ρ) v)) := by
  -- The old coordinates stay small over the larger tuples, so only the new ones need an argument.
  have raise {S : Set ℂ} (a) : smallPolyRoots (σ s) S ⊆ smallPolyRoots (σ (s + 21)) (insert a S) :=
    smallPolyRoots_mono (σ.mono le_self_add) (subset_insert ..)
  have difference : t₀ - ρ ∈ smallPolyRoots (σ (s + 21)) (insert t₀ (range t)) := by small
  -- Conversely `ρ` is small over `v`, by eliminating `t`, and `t₀ = (t₀ - ρ) + ρ`.
  have over_v : ρ ∈ smallPolyRoots (σ (s + 10)) (range v) :=
    mem_smallPolyRoots_trans (finite_range t) (by small) root change.2
  have sum : t₀ - ρ + ρ ∈ smallPolyRoots (σ (s + 21)) (insert (t₀ - ρ) (range v)) :=
    add_mem_smallPolyRoots
    (mem_smallPolyRoots_of_mem (by simp)) (smallPolyRoots_mono (by small) (subset_insert ..) over_v)
  simp only [Fin.range_cons, insert_subset_iff]
  exact ⟨⟨difference, change.1.trans (raise _)⟩, by simpa using sum, change.2.trans (raise _)⟩

variable (W φ Θ) in
/-- The coordinates `v` *resolve* the set `A` of functions at the valuation ring `W`, where `φ`
gives the values of functions at a point. Take any ring `C` of germs along a curve through the point
(`IsRingOfGerms`: no unramified covers by the auxiliary functions `Θ`, and sums of units are units
unless their values cancel at `W`). If the `v i` are units of `C` or zero, so are the members of `A`
and their differences. For instance `v` resolves `{0, ∏ v i}`. -/
def Resolves (v : Fin n → ℂ) (A : Set ℂ) : Prop :=
  ∀ ⦃C⦄, IsRingOfGerms W φ Θ C → range v ⊆ C.unitsOrZero → A ∪ (A - A) ⊆ C.unitsOrZero

theorem Resolves.mono {A Θ'} {v : Fin n → ℂ} (resolves : Resolves W φ Θ v A) (le : Θ ⊆ Θ') :
    Resolves W φ Θ' v A := fun _ germs ↦ resolves
  { germs with
    subset_of_isUnramified cover inside := germs.subset_of_isUnramified cover (inside.trans le) }

/-- Let `h = 0` contain the poles, zeros and branch points of the functions `ξ i` in `Θ`, and the
points where two of them meet (`IsDiscriminant`). If `t` and `h (t)` are units or zero in a ring `C`
of germs along a curve (`IsRingOfGerms`, as in `Resolves`), so are the `ξ i` and their
differences. -/
theorem IsRingOfGerms.subset_unitsOrZero_of_isDiscriminant {C : Subring ℂ}
    (germs : IsRingOfGerms W φ Θ C) {ι : Type} {ξ : ι → ℂ} {t : Fin n → ℂ} {h g}
    (disc : IsDiscriminant t ξ h g) (le : range ξ ⊆ Θ)
    (units : insert (aeval t h) (range t) ⊆ C.unitsOrZero) :
    range ξ ∪ (range ξ - range ξ) ⊆ C.unitsOrZero := by
  -- The ring `C` contains `t` and `1 / h (t)`, so also the unramified functions `ξ`.
  obtain ⟨⟨-, inverse⟩, coords⟩ := insert_subset_iff.1 units
  have base : coordinatesOff t h ⊆ C := insert_subset inverse fun _ ha ↦ (coords ha).1
  have mem (i) : ξ i ∈ C := germs.subset_of_isUnramified (disc.isUnramified base) le ⟨i, rfl⟩
  -- The discriminant clears the poles of the inverses, and `C` is normal.
  have unit {a} (ha : a ∈ C) (growth : IsIntegralOfGrowth g g t (aeval t h * a⁻¹)) :
      a ∈ C.unitsOrZero :=
    ⟨ha, germs.mem_of_mem_integralOver (inv_mem (subset_adjoin _ _ ha))
      (disc.mem_integralOver base growth)⟩
  rintro _ (⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩)
  · exact unit (mem i) (disc.mul_inv i)
  · exact unit (sub_mem (mem i) (mem j)) (disc.sub i j 1 fun _ _ ↦ rfl)

variable (φ) in
/-- The finite set `𝒱` of coordinate systems resolves the set `A` of functions of the coordinates
`t` away from the integer `m`, with all bounds given by `g`. Here `φ` gives the values of functions
at a point, and a valuation ring `W` of `ℂ` stands for a prime. The systems imitate the charts of a
resolution of singularities over `ℤ[1 / m]`. -/
structure IsResolvingAtlas (g : ℕ) (t : Fin n → ℂ) (A : Set ℂ) (m : ℕ) (𝒱 : Finset (Fin n → ℂ)) :
    Prop where
  /-- The integer whose primes are left out is positive and at most `2 ^ g`. -/
  mem_Ioc : m ∈ Ioc 0 (2 ^ g)
  card_le : 𝒱.card ≤ g
  /-- Old and new coordinates satisfy equations over each other, of degree and logarithmic height at
  most `g`. -/
  small : ∀ v ∈ 𝒱, range v ⊆ smallPolyRoots g (range t) ∧ range t ⊆ smallPolyRoots g (range v)
  /-- At each `W` that has `m` as a unit and contains the values of `t`, some system has integral
  values and makes the members of `A` and their differences units or zero along monomial curves. -/
  exists_resolves (W : ValuationSubring ℂ) (unit : W.valuation m = 1)
    (integral : ∀ i, φ (t i) ∈ W) :
    ∃ v ∈ 𝒱, (∀ i, φ (v i) ∈ W) ∧ Resolves W φ (smallPolyRoots g (range t)) v A

/-- **Jung's method.** Let `σ` be a fast growing sequence, and fix `φ`, which gives the values of
functions at a point. Let at most `σ s` functions `ξ i` satisfy equations of degree and logarithmic
height at most `σ s` over `n ≤ σ.dim s` coordinates `t`. Then some finite set `𝒱` of coordinate
systems resolves the `ξ i` away from an integer `m`, with the bound `σ (s + 20 + 42 n)`
(`IsResolvingAtlas`); both may depend on `φ`. The discriminant costs `20` levels. Each coordinate
costs `42` more: `21` to pass to the roots of a discriminant, and `21` for the new coordinate. -/
theorem exists_forall_resolves {ι : Type} [Fintype ι] {ξ : ι → ℂ} {t : Fin n → ℂ}
    (few : Fintype.card ι ≤ σ s) (small : range ξ ⊆ smallPolyRoots (σ s) (range t))
    (hn : n ≤ σ.dim s) :
    ∃ m 𝒱, IsResolvingAtlas φ (σ (s + 20 + 42 * n)) t (range ξ) m 𝒱 := by
  -- Induct on `n`. In both cases take a discriminant `h` of `ξ` first: it is enough to make `t`
  -- and `h` units.
  induction n generalizing s ι with
    obtain ⟨h, disc : IsDiscriminant t ξ h (σ (s + 20))⟩ :=
      exists_isDiscriminant few (range_subset_iff.1 small)
  | zero =>
    -- Without variables `h` is an integer `m`. It is a unit at the places prime to `|m|`.
    obtain ⟨m, rfl⟩ := C_surjective _ h
    have bound : m.natAbs ∈ Ioc 0 (2 ^ σ (s + 20)) :=
      ⟨by simpa using disc.ne, by simpa only [coeff_zero_C] using disc.polySizeLE.natAbs_coeff_le 0⟩
    refine ⟨m.natAbs, {t}, {
      mem_Ioc := bound
      card_le := σ.one_le _
      small := by simp [range_eq_empty]
      exists_resolves W prime integral := ⟨t, by simp, integral, fun C germs units ↦ ?_⟩ }⟩
    refine germs.subset_unitsOrZero_of_isDiscriminant disc (by small) (insert_subset ?_ units)
    obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg <;>
      simpa [Subring.unitsOrZero] using germs.natCast_mem prime
  | succ n ih =>
    -- The numbers `h (t₀, t)`, `t₀`, `t i` are products of members `a` of `Φ` and of `t₀ - a`.
    classical
    cases t using Fin.consCases with | cons t₀ t =>
    replace hn : n ≤ σ.dim s := n.le_succ.trans hn
    obtain ⟨Φ, zero_mem, Φ_few : Φ.card ≤ σ (s + 21), roots, products :
        insert (aeval (Fin.cons t₀ t) h) (range (Fin.cons t₀ t)) ⊆
          Submonoid.closure ((Φ : Set ℂ) ∪ (t₀ - ·) '' Φ)⟩ :=
      exists_insert_aeval_subset_closure disc.polySizeLE (by small) t₀ t
    -- Take the systems `𝒱` for `Φ` over `t`. Their level is `r`, and ours is `r + 21`.
    obtain ⟨m, 𝒱, ⟨m_pos, m_le⟩, card_le, change, serves⟩ :=
      ih (ξ := ((↑) : Φ → ℂ)) (s := s + 21) (by simpa) (by simpa) (by small)
    set r := s + 21 + 20 + 42 * n with r_eq
    rw [show s + 20 + 42 * (n + 1) = r + 21 by omega]
    replace roots : ↑Φ ⊆ smallPolyRoots (σ r) (range t) := fun a ha ↦ by small [roots ha]
    -- Add the coordinates `t₀ - ρ`, for `ρ ∈ Φ`.
    let 𝒱' : Finset (Fin (n + 1) → ℂ) := .image₂ (fun ρ v ↦ Fin.cons (t₀ - ρ) v) Φ 𝒱
    refine ⟨m, 𝒱', {
      mem_Ioc := ⟨m_pos, by small⟩
      card_le := (Finset.card_image₂_le ..).trans (by small)
      small := Finset.forall_mem_image₂.2 fun ρ hρ v hv ↦
        cons_mem_smallPolyRoots (by small) (roots hρ) (change v hv)
      exists_resolves W prime integral := ?_ }⟩
    -- At a valuation ring take `ρ` nearest to `t₀` in value. It is at least as near as zero.
    obtain ⟨v, hv, v_integral, resolves⟩ := serves W prime (integral ·.succ)
    obtain ⟨ρ, hρ, nearest⟩ :
        ∃ ρ ∈ Φ, ∀ a ∈ Φ, W.valuation (φ (t₀ - ρ)) ≤ W.valuation (φ (t₀ - a)) :=
      Φ.exists_min_image _ ⟨0, zero_mem⟩
    have first : φ (t₀ - ρ) ∈ W :=
      W.mem_of_valuation_le_one _ ((nearest 0 zero_mem).trans (by simpa using integral 0))
    refine ⟨Fin.cons (t₀ - ρ) v, Finset.mem_image₂_of_mem hρ hv, Fin.cases first v_integral,
      fun C germs units ↦ ?_⟩
    -- In a ring of germs the roots `a` and their differences are units. So are the factors
    -- `t₀ - a = (ρ - a) + (t₀ - ρ)` of `h`, as sums without cancellation.
    rw [Fin.range_cons, insert_subset_iff] at units
    have apart : ↑Φ ∪ (↑Φ - ↑Φ) ⊆ (C.unitsOrZero : Set ℂ) := by
      simpa using resolves.mono (smallPolyRoots_mono (by small) (by simp)) germs units.2
    have factor (a) (ha : a ∈ Φ) : t₀ - a ∈ C.unitsOrZero := by
      simpa using
        germs.add_mem (apart (.inr (sub_mem_sub hρ ha))) units.1 (by simpa using nearest a ha)
    have generators : ↑Φ ∪ (t₀ - ·) '' Φ ⊆ (C.unitsOrZero : Set ℂ) :=
      union_subset (subset_union_left.trans apart) (image_subset_iff.2 factor)
    exact germs.subset_unitsOrZero_of_isDiscriminant disc (by small)
      (products.trans (Submonoid.closure_le.2 generators))

end Ramification

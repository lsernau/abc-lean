import Lib.Chevalley.Witt.Lang
import Lib.Padic.Display.Basic
import Lib.Padic.Ring.WittValuation

/-!
# Ordinary displays and their slope decomposition

This file puts ordinary Frobenius matrices in normal form. Let `𝔤` be a split semisimple Lie algebra
over `ℤ`, graded in the degrees `-1`, `0`, `1` by the Hodge cocharacter `μ`; let `A` be a `p`-adic
ring and `F = A[1 / p]`. A *display* is a matrix `b = u μ(p)` with `u` invertible over `A`; here `u`
is an automorphism of `𝔤`. It is *ordinary* if the Hasse invariant, the minor of `u` in degree `-1`,
is a unit. A change of frame `q` replaces `b` by `q⁻¹ b φ(q)`, where `φ` is Frobenius.

Let `p` be large. Successive approximation on the big cell of the flag variety
(`exists_inv_mul_mul_mem`) gives a frame in which an ordinary display preserves the Hodge
filtration, if `φ` is bijective: apply it to `φ⁻¹`. Applied to `-μ`, for any `φ`, it brings a
display that preserves the filtration to the form `m μ(p)`, with `m` in the Levi subgroup of `μ`
(`exists_slope_decomposition`). Over the Witt vectors of a valuation ring of an algebraically closed
field of characteristic `p`, Lang's theorem then makes `m = 1` if `b`
lies in the identity component (`IsDisplay.exists_conj_eq`). The automorphisms of the isocrystal
`μ(p)` that keep the bracket come from the Levi subgroup over `ℚ_p`
(`exists_mem_levi_map_ofPadic_eq`). These results are used in `Lib.Chevalley.Hodge.Displacement` and
`New.Period.Crystalline`.

Reference: Bakker, Shankar, Tsimerman, Integral canonical models of exceptional Shimura varieties,
2024, §8.1, Props 8.3–8.4; Katz, Slope filtration of F-crystals, 1979; cf. Lang, Algebraic groups
over finite fields, 1956.
-/

open Matrix ChevalleyLattice

namespace MinusculeChevalleyLattice

variable {n d p : ℕ} {H : MinusculeChevalleyLattice n d} {A F : Type} [CommRing A]
    [IsPadicRing p A] [CommRing F]
  [Algebra A F] [Algebra ℚ F] [IsRationalization A F]

/-! ### Changes of frame over a `p`-adic ring -/

/-- **The twisted big cell.** Let `A` have large characteristic: the positive integers up to a bound
that depends on `H` are units. Let `φ` be an endomorphism of `A`, and let `g` be an automorphism of
`𝔤_A` whose Hasse invariant is a unit. Then for some vector `Y` of degree `-1` the product
`exp (-p φ Y) g exp Y` is *filtered*: it preserves the Hodge filtration. -/
theorem exists_inv_mul_mul_mem (hA : H.IsLargeCharacteristic A) (φ : A →+* A) {g : GL (Fin n) A}
    (hg : g ∈ H.autGroup A) (unit : IsUnit (H.hasseInvariant g.1)) :
    ∃ Y, (H.translation ((p : A) • φ ∘ Y))⁻¹ * g * H.translation Y ∈ H.parabolic A H.μ := by
  -- Thanks to the factor `p`, the product `g' Y = exp (-p φ Y) g` modulo `p ^ (m + 1)` depends only
  -- on `Y` modulo `p ^ m`.
  let I := Ideal.span {(p : A)}
  let π (m : ℕ) := Ideal.Quotient.mk (I ^ (m + 1))
  let g' (Y) := (H.translation ((p : A) • φ ∘ Y))⁻¹ * g
  have near {m Y Y'} (close : ∀ a, Y' a - Y a ∈ I ^ m) : (g' Y').map (π m) = (g' Y).map (π m) := by
    have same : π m ∘ ((p : A) • φ ∘ Y') = π m ∘ ((p : A) • φ ∘ Y) :=
      funext fun a ↦ Ideal.Quotient.eq.2 <| by
        simpa [pow_succ', mul_sub] using Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (p : A))
          (Ideal.map_mem_pow φ.span_natCast_le_comap (close a))
    simp [g', map_translation hA, same]
  -- So `g' Y` is `g` modulo `p`. Its Hasse invariant is a unit, and it lies in the big cell, with a
  -- coordinate `T Y`.
  have cell (Y) : ∃ Y', g' Y * H.translation Y' ∈ H.parabolic A H.μ := by
    have reduced : (g' Y).map (π 0) = g.map (π 0) := by simpa [g'] using near (Y := 0) (by simp)
    have close : ↑p ∣ H.hasseInvariant (g' Y).1 - H.hasseInvariant g.1 := by
      simpa [map_hasseInvariant, π, I, Ideal.Quotient.eq, Ideal.mem_span_singleton] using
        congr(H.hasseInvariant ($reduced).1)
    exact (exists_mul_translation_mem_filtered_iff hA
      (mul_mem (inv_mem translation_mem_parabolic_neg.1) hg)).2
      (IsAdicComplete.isUnit_of_dvd_sub unit close)
  choose T filtered using cell
  -- The map `T` gains one order. So it has a fixed point.
  have gains (Y Y') (m : ℕ) (close : ∀ a, Y' a - Y a ∈ I ^ m) (a) :
      T Y' a - T Y a ∈ I ^ (m + 1) := by
    have image : π m ∘ T Y' = π m ∘ T Y :=
      comp_eq_of_map_eq hA (near close) (filtered Y') (filtered Y)
    exact Ideal.Quotient.eq.1 (congrFun image a)
  obtain ⟨Y, fixed⟩ := IsAdicComplete.exists_isFixedPt I gains
  exact ⟨Y, by simpa only [fixed] using filtered Y⟩

variable [Fact p.Prime]

/-- **The slope decomposition.** Let `A` have large characteristic, and let `q` preserve the Hodge
filtration. Then `u⁻¹ q μ(p) φ(u) = m μ(p)` for some `m` in the Levi subgroup over `A` and some `u`
in the identity component that preserves the Hodge filtration. -/
theorem exists_slope_decomposition (hA : H.IsLargeCharacteristic A) (φ : A →+* A) {q}
    (filtered : q ∈ H.parabolic A H.μ) :
    ∃ u ∈ H.identityComponent A ⊓ H.parabolic A H.μ, ∃ m ∈ H.levi A H.μ,
      u.rationalize⁻¹ * (q.rationalize * H.cocharacterAtPrime p H.μ) * (u.map φ).rationalize =
        (m.rationalize * H.cocharacterAtPrime p H.μ : GL _ F) := by
  -- For the cocharacter `-μ` there is an `X` of degree one such that, with `u = exp X` and
  -- `u' = exp (p φ X)`, the filtered product `m = u'⁻¹ q⁻¹ u` also preserves the opposite
  -- filtration.
  obtain ⟨X, lower⟩ := exists_inv_mul_mul_mem (H := H.opposite) (p := p) hA φ (inv_mem filtered).1
    (isUnit_hasseInvariant_of_mem_opposite (by rwa [neg_neg, inv_mem_iff]))
  let u := H.opposite.translation X
  let u' := H.opposite.translation ((p : A) • φ ∘ X)
  let m := u'⁻¹ * q⁻¹ * u
  have upper : m ∈ H.parabolic A H.μ :=
    mul_mem (mul_mem (inv_mem opposite_translation_mem) (inv_mem filtered)) opposite_translation_mem
  -- Conjugation by `μ(p)` multiplies vectors of degree one by `p`.
  have across : (H.cocharacterAtPrime p H.μ)⁻¹ * u'.rationalize =
      ((u.map φ).rationalize * (H.cocharacterAtPrime p H.μ)⁻¹ : GL _ F) := by
    rw [← cocharacter_neg, H.opposite.map_translation hA φ]
    exact H.opposite.cocharacterAtPrime_mul_translation hA
  exact ⟨u, ⟨H.opposite.translation_mem_classStabilizer, opposite_translation_mem⟩, m⁻¹,
    inv_mem (parabolic_inf_parabolic_neg.le ⟨upper, lower⟩),
    by simp [m, mul_assoc, eq_mul_of_mul_inv_eq across.symm]⟩

/-! ### Displays over the Witt vectors of an algebraically closed field -/

open WittVector

variable {K : Type} [Field K] [CharP K p] [IsAlgClosed K]

local notation "𝕎" => WittVector p K
local notation "σ" => RingHom.rationalize (frobenius : 𝕎 →+* 𝕎)

section

variable {R : Type} [CommRing R] [IsDomain R] [ValuationRing R] [CharP R p] [PerfectRing R p]
  [Algebra R K] [IsFractionRing R K]

local notation "𝕍" => WittVector p R
local notation "ι" => WittVector.map (p := p) (algebraMap R K)

/-- **A filtered display over `W(R)` is constant**, for a valuation ring `R` of `K`. In large
characteristic, if a display `b` preserves the Hodge filtration and lies in the identity component,
then `q⁻¹ b σ(q) = μ(p)` for an integral automorphism `q` that preserves the filtration. -/
theorem IsDisplay.exists_conj_eq {b : GL (Fin n) (Rationalization 𝕍)} (hb : H.IsDisplay p 𝕍 b)
    (good : H.IsLargeCharacteristic 𝕍) (filtered : b ∈ H.parabolic _ H.μ)
    (inner : b.map (ι).rationalize ∈ H.identityComponent (FractionRing _)) :
    ∃ q ∈ (H.parabolic 𝕍 H.μ).mapRat, q⁻¹ * b * q.map (frobenius : 𝕍 →+* 𝕍).rationalize =
      H.cocharacterAtPrime p H.μ := by
  -- In a frame `u` the display is `m μ(p)`, with `m` in the Levi subgroup.
  obtain ⟨q, hq, rfl⟩ := hb.exists_mem_autGroup filtered.1
  rw [mul_mem_cancel_right (levi_le_parabolic cocharacter_mem_gradedAut)] at filtered
  obtain ⟨u, ⟨u_inner, hu⟩, m, hm, conj⟩ :=
    exists_slope_decomposition (p := p) (F := Rationalization 𝕍) good frobenius
      ((map_mem_parabolic_iff
        ((RingHom.injective_iff_ker_eq_bot _).1 (IsRationalization.injective 𝕍)) hq).1 filtered)
  -- As `b` and `u` lie in the identity component over `W(K)`, so do `m μ(p)` and `m`.
  have m_inner : (m.rationalize * H.cocharacterAtPrime p H.μ).map (ι).rationalize ∈
      H.identityComponent (FractionRing 𝕎) := by
    rw [← conj, map_mul, map_mul]
    apply_rules [mul_mem, inv_mem, map_mem_identityComponent]
  rw [map_mul_cocharacterAtPrime_mem_identityComponent_iff good] at m_inner
  -- By Lang's theorem for the Levi subgroup, `c m = σ(c)` over `W(K)`. The solution has no poles.
  obtain ⟨C, hC, solves⟩ := (good.map ι).exists_lang m_inner (map_mem_gradedAut ι hm)
  obtain ⟨c, ⟨-, hc : c ∈ H.levi 𝕍 H.μ⟩, lang⟩ : ∃ c ∈ _, c * m = c.map frobenius := by
    simpa only [one_mul] using
      good.exists_map_frobenius_eq_of_isFractionRing (a := 1) hC (by simp [solves])
  -- Take the frame `u c⁻¹`.
  have central : Commute (H.cocharacterAtPrime p H.μ) (c.map frobenius).rationalize :=
    commute_cocharacter_of_mem_gradedAut (map_mem_gradedAut _ (map_mem_gradedAut _ hc)) _
  refine ⟨(u * c⁻¹).rationalize, ⟨_, mul_mem hu (levi_le_parabolic (inv_mem hc)), rfl⟩, ?_⟩
  calc _ = (c * m).rationalize * H.cocharacterAtPrime p H.μ * (c.map frobenius).rationalize⁻¹ := by
        rw [map_mul _ c m, mul_assoc c.rationalize, ← conj]
        simp [mul_assoc]
    _ = H.cocharacterAtPrime p H.μ := by rw [lang, central.symm.mul_inv_cancel]

end

/-- **The automorphisms of the constant isocrystal.** Let `g` be an automorphism of the Lie algebra
over `W(K)[1 / p]` with `g μ(p) = μ(p) σ(g)`. Then `g` comes from the Levi subgroup over `ℚ_p`. -/
theorem exists_mem_levi_map_ofPadic_eq {g : GL (Fin n) (FractionRing 𝕎)} (hg : g ∈ H.autGroup _)
    (eq : g * H.cocharacterAtPrime p H.μ = H.cocharacterAtPrime p H.μ * g.map σ) :
    ∃ u ∈ H.levi ℚ_[p] H.μ, u.map (ofPadic p K) = g := by
  -- An entry `x` that raises the degree by `d` is `p ^ d σ x`. As `x = u p ^ r` with a unit `u`, it
  -- has the valuation of `σ x`. So `d = 0`.
  let v := ValuationRing.valuation 𝕎 (FractionRing 𝕎)
  have integers : v.Integers 𝕎 := ValuationRing.integers ..
  have levi : g ∈ H.levi _ H.μ := mem_gradedAut_perp_iff.2 ⟨hg, fun s t ne ↦ by
    have scaled : g s t = p ^ (H.degree H.μ s - H.degree H.μ t) * σ (g s t) := by
      simpa [← eq] using
        H.cocharacter_mul_mul_inv_apply (ν := H.μ) (μ := H.μ) (IsUnit.natCast p).unit (g.map σ) s t
    have same : v (σ (g s t)) = v (g s t) := by
      obtain ⟨r, u, entry : g s t = _⟩ :=
        IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (R := 𝕎) (irreducible p) ne
      simp [entry, Units.smul_def, Algebra.smul_def, integers.one_of_isUnit, IsUnit.map]
    have lt : v p < 1 := by simpa using integers.valuation_irreducible_lt_one (irreducible p)
    have one : v p ^ (H.degree H.μ s - H.degree H.μ t) = 1 := by
      simpa [same, ne] using congr(v $scaled)
    rwa [zpow_eq_one_iff_right₀ zero_le lt.ne, sub_eq_zero] at one⟩
  -- So `g` commutes with `μ(p)`, and Frobenius fixes it.
  rw [← (commute_cocharacter_of_mem_gradedAut levi _).eq, mul_right_inj] at eq
  obtain ⟨u, rfl⟩ := g.exists_map_eq_of_forall_mem_range (ofPadic p K) fun s t ↦
    FractionRing.frobenius_eq_self_iff.1 congr($eq.1 s t).symm
  exact ⟨u, (map_mem_gradedAut_iff (RingHom.injective _)).1 levi, rfl⟩

end MinusculeChevalleyLattice

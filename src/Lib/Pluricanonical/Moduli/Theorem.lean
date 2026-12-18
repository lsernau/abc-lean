import Lib.Pluricanonical.Moduli.Integrality
import Lib.Pluricanonical.FibrePower.Basic

/-!
# The theorem of Viehweg and Zuo

This file concludes the proof that the moduli of a family of varieties of general type carry a
logarithmic tensor (`HasModuli.viehweg_zuo`). Let `K / ℚ` be the function field of the base, `R / K`
that of the generic fibre, and `τ` independent moduli in `K` (`HasModuli`). The boundary `Δ` is a
set of valuation rings of `K` outside which a given projective model of `R` is smooth. Then for some
nonzero multilinear form `π` in the `dτ i` the tensor `π ⊗ (dτ)²` and its multiples by the `τ i` are
regular on vector fields tangent to the boundary. The rank of `π` is bounded by a value of `σ`, a
fast increasing sequence in which all bounds are stated (`GrowthScale`).

By the fibre power theorem a subfield of a fibre power has a pluricanonical form that vanishes on
the poles of `τ` (`HasModuli.exists_vanishesOnPoles`). On the fibres it has logarithmic poles
(`Moduli.Integrality`). The source gets the tensor by iterating a Higgs field. Here one reduces
modulo large `p`, and differences of lifts of Frobenius modulo `p²`, as in Deligne–Illusie, take the
place of the Higgs field (`arakelov_inequality` in `Lib.Cartier.Period.LeadingPart`; it yields a
tensor, not a numerical inequality). In the source's terms the tensor spans a sheaf `𝒜` of rank one
with `κ(𝒜)` at least the number of moduli. The theorem is used in
`New.Faltings.Shafarevich.GeneralType.SmallModel`.

Reference: Viehweg, Zuo, Base spaces of non-isotrivial families of smooth minimal models, 2002, Thm
1.4; Popa, Schnell, Viehweg's hyperbolicity conjecture for families with maximal variation, 2017,
Thms A, B.
-/

open FunctionField Set Size IntermediateField Cartier

namespace Shafarevich.HasModuli

variable {K R : Type} [Field K] [CharZero K] [Field R] [Algebra K R] {σ : GrowthScale}
  [IsIntegrallyClosedIn K R] {s m n r p : ℕ} {b : Finset K} {ξ : Fin r → R} {τ : Fin p → K}
  {z : Fin n → R} (h : HasModuli σ s m b ξ (range τ) z) (independent : AlgebraicIndependent ℚ τ)
  (hσ : σ.Absorbs id)
include h independent hσ

/-- **Viehweg's form**, which vanishes to high order on the poles of the moduli. The moduli `τ` are
functions on the base that determine the fibre up to finitely many choices (`HasModuli`); let them
be independent, and `p` in number. Let `L / K` be a power of `R` with `σ (s + 200)` factors, as many
as the fibre power theorem needs. For some transcendence basis `y` of `L / K` a nonzero form
`c (dτ dy)^l` is regular on a subfield of `L` with the coordinates `τ` and `y` over `ℚ`, also after
multiplication by `(a ^ (p + 2)) ^ l` for each `a` among the `τ`. So the form vanishes on
`(p + 2) l` times their polar divisor. -/
theorem exists_vanishesOnPoles {L : Type} [Field L] [CharZero L] [Algebra K L]
    {ι : Fin (σ (s + 200)) → R →ₐ[K] L} (power : IsFibrePower K ι) :
    ∃ y : Fin (σ (s + 200) * n) → L, IsTranscendenceBasis K y ∧ ∃ l > 0, ∃ c ≠ 0,
      ∀ a ∈ insert 1 (range τ), IsRegularOnSubfield l (algebraMap K L (a ^ (p + 2)) ^ l * c)
        (Sum.elim (algebraMap K L ∘ τ) y) := by
  let N := σ (s + 200)
  -- The field of the pointed moduli has the coordinates `v`: the copies of `z` and the `τ`.
  let M := pointedModuli ξ z τ ι
  let v := tupleCoordinates ξ z τ ι id
  have basis : IsTranscendenceBasis ℚ v :=
    h.isTranscendenceBasis_tupleCoordinates power.2 independent
  -- The form `c` of the fibre power theorem has weight `l`. It vanishes on `(p + 2) l` times the
  -- poles of the moduli.
  let l := (Fintype.card (Fin N)).factorial * m
  have order_le : p + 2 ≤ σ (s + 8) := by small [h.le_of_injective hσ independent.injective]
  obtain ⟨c, c_ne, -, zeros : ∀ g ∈ polesLE ℚ (v ∘ .inr) (σ (s + 8)),
      c * g ^ l ∈ pluriforms ℚ v l⟩ :=
    h.fibre_power_theorem power independent hσ (by simp)
  -- Number the copies of `z` as `y`. Then `w = (τ, y)` are the coordinates `v` in another order.
  let number : Fin (N * n) ≃ Fin N × Fin n := finProdFinEquiv.symm
  let y (j) := ι (number j).1 (z (number j).2)
  have hy : IsTranscendenceBasis K y := (power.isTranscendenceBasis h.fibre).comp_equiv number
  let order := (Equiv.sumComm ..).trans (number.sumCongr (.refl (Fin p)))
  let w := v ∘ order
  have hw : IsTranscendenceBasis ℚ w := basis.comp_equiv order
  have w_eq : M.val ∘ w = Sum.elim (algebraMap K L ∘ τ) y :=
    funext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl)
  refine ⟨y, hy, l, by positivity [h.pos], c, mod_cast c_ne, fun a ha ↦ ?_⟩
  -- The function `a` lies in `M`, and `c (a ^ (p + 2)) ^ l` is the regular form in question.
  obtain ⟨a₀, eq, poles⟩ : ∃ a₀ : M, a₀ = algebraMap K L a ∧
      a₀ ^ (p + 2) ∈ polesLE ℚ (v ∘ .inr) (σ (s + 8)) := by
    obtain rfl | ⟨i, rfl⟩ := ha
    · exact ⟨1, by simp, by simpa using one_mem_polesLE⟩
    · exact ⟨v (.inr i), rfl, polesLE_mono order_le (pow_mem_polesLE i)⟩
  have regular : c * (a₀ ^ (p + 2)) ^ l ∈ pluriforms ℚ w l := by
    rw [pluriforms_comp_equiv]
    exact zeros _ poles
  have value : M.val (c * (a₀ ^ (p + 2)) ^ l) = algebraMap K L (a ^ (p + 2)) ^ l * c := by
    rw [mul_comm]
    simp [eq]
  exact ⟨M, w, inferInstance, hw, w_eq, _, regular, value⟩

/-- **Viehweg–Zuo.** Let `ξ` be the generic point of a birational `m`-canonical image of `R / K`, of
dimension `n`. Let `τ` be moduli: functions on the base that determine the image up to finitely many
choices, with `m` and the degrees and logarithmic heights of their equations at most `σ s`
(`HasModuli`). Let them be algebraically independent. Let the homogeneous coordinates `x` in `R` be
a smooth model over each valuation ring of `K` outside the boundary `Δ`. Then for some tensor
`π ≠ 0` in the `dτᵢ` the tensor `π ⊗ (dτ)²` and its multiples by the `τᵢ` have only logarithmic
poles, along the boundary (`HasViehwegZuoSheaf`). The number `d` of factors `dτᵢ` in `π` is at most
`σ (s + 200) n`. -/
theorem viehweg_zuo (fg : Algebra.EssFiniteType ℚ K) {ν : Type} [Finite ν] {x : ν → R}
    {Δ : Set (ValuationSubring K)} (smooth : ∀ O ∉ Δ, IsSmoothModel O n x) :
    ∃ d ≤ σ (s + 200) * n, HasViehwegZuoSheaf ℚ Δ τ d := by
  -- The moduli are coordinates `t` of the algebraic closure `E` of `ℚ(τ)` in `K`.
  obtain ⟨E, _, t, ht, rfl⟩ : ∃ (E : IntermediateField ℚ K) (_ : IsIntegrallyClosedIn E K)
      (t : Fin p → E), IsTranscendenceBasis ℚ t ∧ τ = (t · : Fin p → K) :=
    ⟨_, inferInstance, _, independent.isTranscendenceBasis_algebraicHull, rfl⟩
  -- Viehweg's form `c (dt dy)^l` lives on a subfield of a fibre power `L` with the factors `I`.
  let I := Fin (σ (s + 200))
  obtain ⟨L, _, _, ι, power⟩ := exists_isFibrePower I h.fg
  have : CharZero L := Algebra.charZero_of_charZero K L
  have : IsIntegrallyClosedIn K L := power.isIntegrallyClosedIn
  obtain ⟨y, hy, l, l_pos, c, c_ne, form : ∀ a ∈ insert 1 (range (t · : Fin p → K)),
      IsRegularOnSubfield l (algebraMap K L (a ^ (p + 2)) ^ l * c)
        (Sum.elim (algebraMap K L ∘ (t ·)) y)⟩ :=
    h.exists_vanishesOnPoles independent hσ power
  -- Reduce modulo almost all primes. The form is defined over `E`, as the fields `∂/∂tᵢ` are
  -- logarithmic at the trivial valuation of `E`.
  obtain ⟨𝓡⟩ := nonempty_reduction (fg.trans (power.fg h.fg))
  have generic : 𝓡.HasBoundedPrimitives K y l c E E := by
    have regular : IsRegularOnSubfield l c (Sum.elim (algebraMap E L ∘ t) y) := by
      simpa using! form 1 (mem_insert ..)
    have bounded :
        𝓡.HasBoundedPrimitives K y l (algebraMap E L (jacobian (partials ℚ t) t) ^ l * c) E E :=
      hasBoundedPrimitives_of_logarithmic regular hy ValuationSubring.isOver_top
        (fun _ _ ↦ trivial) 𝓡 l_pos (hS := fun a _ ↦ a.2) (hU := (·.2))
    -- The Jacobian of `t` on its partial derivatives is one.
    simpa [ht.jacobian_self] using bounded
  -- Arakelov's inequality gives the tensor. It asks for the relative forms of the regular forms
  -- `ω = a^((p + 2) l) c`, for `v` tangent to the boundary at a prime divisor `O`.
  refine arakelov_inequality ht hy l_pos c_ne generic fun O hO v tangent a ha ↦ ?_
  let ω := algebraMap K L (a ^ (p + 2)) ^ l * c
  have regular : IsRegularOnSubfield l ω (Sum.elim (algebraMap K L ∘ (t ·)) y) := form a ha
  suffices 𝓡.HasBoundedPrimitives K y l (algebraMap K L (jacobian v (t ·)) ^ l * ω)
      O {b | O ∉ Δ → O.valuation b = 1} by
    simpa [ω, mul_pow, mul_assoc, mul_left_comm] using this
  by_cases boundary : O ∈ Δ
  · -- On the boundary tangent fields are logarithmic, and the last set is all of `K`.
    have logarithmic (j a) : v j a / a ∈ O := (tangent j).logDeriv_mem a boundary
    exact hasBoundedPrimitives_of_logarithmic regular hy hO.isOver logarithmic 𝓡 l_pos
      (hS := fun _ ↦ id) (hU := fun _ ↦ absurd boundary)
  · -- Off the boundary tangent fields preserve `O`, so the relative form is regular in all étale
    -- coordinates `w` over `O`.
    have : IsDiscreteValuationRing O := hO.isDiscreteValuationRing
    have preserves (j) : ∀ a ∈ O, v j a ∈ O := fun _ ha ↦ (tangent j).apply_mem ha
    have values (B : Subalgebra O L) (w) (hB : IsLocalCoordinates B w) :
        algebraMap K L (jacobian v (t ·)) ^ l * ω * jacobian (partials K w) y ^ l ∈ B :=
      mul_jacobian_pow_mem_of_isLocalCoordinates regular hO.isOver preserves hB
    -- The power of the model, in its Segre embedding, is smooth too.
    have model : IsSmoothModel O (σ (s + 200) * n) fun c : I → ν ↦ ∏ a, ι a (x (c a)) :=
      (smooth O boundary).segre (j := (ι · |>.restrictScalars O)) power.adjoin_eq_top
        (by simp [hy.trdeg_eq_fintypeCard])
    exact hasBoundedPrimitives_of_isSmoothModel model 𝓡 hy l_pos (hU := fun _ unit _ ↦ unit) values

end Shafarevich.HasModuli

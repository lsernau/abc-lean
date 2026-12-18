import Lib.BDivisor.Volume
import Lib.Combinatorics.MonomialsOfDegree
import Lib.Polynomial.Multivariate.Taylor
import Lib.Field.Automorphism.GenericPoint
import Lib.PowerSeries.Jets

/-!
# A zero at an isolated base point lowers the volume

This file proves a bound of Seshadri type, in the form of a drop of the volume. Let `E / k` be a
function field of dimension `n` in characteristic zero; a b-divisor is a `ℚ`-Cartier divisor on some
model. A point is given by the Taylor expansion `σ : A → C⟦X₁, …, Xₙ⟧` of the functions `A` that are
regular there. For the generic point `A = E`, and for a point over `k` one has `C = k`.

Let the germs of the sections of `Γ` at a point over `k` span `1` and the variables, and let the
point be isolated among the common zeros of the germs that vanish to order `μ`
(`IsIsolatedOrigin`; in this file "isolated" always includes the first condition).
Then for a fixed `N` the sections of `(N + l) Γ` give all jets below
degree `l μ`. So a zero of order `μ` there lowers the volume of `Γ` by at least `μⁿ`
(`FunctionField.volume_add_pow_le_of_isIsolatedOrigin`). If the point is general, the same holds for
each `Λ` with `Λ - Γ` big (`FunctionField.exists_finset_volume_add_pow_le`). If `k` is uncountable
and algebraically closed, `C / k` has finite transcendence degree and the generic point is isolated
in this way, then so are points over `k` that are as general as one likes
(`AlgHom.exists_specialisation`). The results are used in `Lib.BDivisor.Mass` and
`New.Curves.SharpMordell.MilnorWood`.

Reference: Demailly, Singular hermitian metrics on positive line bundles, 1992, Thm 6.4; Ein,
Küchle, Lazarsfeld, Local positivity of ample line bundles, 1995, §1, §3; Lazarsfeld, Positivity I,
2004, ch. 5.
-/

open Filter Module MvPowerSeries

noncomputable section

open FunctionField CartierBDivisor

variable {k E C : Type} [Field k] [Field E] [Field C] [Algebra k E] [Algebra k C]
  {n μ : ℕ} {Λ Γ : CartierBDivisor k E}

/-! ### Germs of sections -/

/-- Let `y` be a transcendence basis of `E / k`, in characteristic zero, and let `χ` embed `E` in a
field `C`. Then there is a Taylor expansion in the coordinates `y` about `χ(y)`: a homomorphism `τ`
to the power series over `C` with `τ (y i) = χ (y i) + X i`. -/
theorem IsTranscendenceBasis.exists_expansion [CharZero k] {y : Fin n → E}
    (hy : IsTranscendenceBasis k y) (χ : E →ₐ[k] C) :
    ∃ τ : E →ₐ[k] MvPowerSeries (Fin n) C, ∀ i, τ (y i) = .C (χ (y i)) + X i := by
  algebraize [(MvPolynomial.aeval (R := k) y).toRingHom]
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin n) k) E).2 hy.1
  exact (RingHom.FormallySmooth.exists_taylor_expansion (Algebra.FormallySmooth.of_charZero ..)
    χ).imp fun _ ↦ And.left

namespace AlgHom

variable {A : Type} [CommRing A] [Algebra k A] [Algebra A E] (σ : A →ₐ[k] MvPowerSeries (Fin n) C)

/-- The germs of sections of `D` at a point where the functions in `A` have the Taylor expansions
`σ`: the `C`-span of the `σ a` for the sections `a` of `D` in `A`. At the generic point `A = E`. -/
def sectionGerms (D : CartierBDivisor k E) : Submodule C (MvPowerSeries (Fin n) C) :=
  Submodule.span C (σ '' (algebraMap A E ⁻¹' D.sections))

theorem one_mem_sectionGerms {D : CartierBDivisor k E} (nonneg : 0 ≤ D) : 1 ∈ σ.sectionGerms D :=
  Submodule.subset_span ⟨1, fun v ↦ by simpa using nonneg v, map_one σ⟩

/-- A product of `m` germs of sections of `D` is a germ of sections of `m D`. -/
theorem sectionGerms_pow_le (D : CartierBDivisor k E) (m : ℕ) :
    σ.sectionGerms D ^ m ≤ σ.sectionGerms (m • D) := by
  grw [sectionGerms, Submodule.span_pow, ← Set.image_pow, Set.preimage_pow_subset,
    Submodule.pow_subset_pow, Submodule.graded_pow_le sections, sectionGerms]

/-- If the section `y` of `Γ ≥ 0` is a coordinate at the point, the variable is a germ of a
section. -/
theorem X_mem_sectionGerms {y : A} {c : C} {i : Fin n} (nonneg : 0 ≤ Γ)
    (mem : algebraMap A E y ∈ Γ.sections) (eq : σ y = .C c + X i) : X i ∈ σ.sectionGerms Γ := by
  have X_eq : X i = σ y - c • 1 := by simp [eq, smul_eq_C_mul]
  rw [X_eq]
  exact sub_mem (Submodule.subset_span ⟨y, mem, rfl⟩)
    (Submodule.smul_mem _ _ (σ.one_mem_sectionGerms nonneg))

end AlgHom

/-! ### From the generic point to points over `k` -/

/-- **Very general points.** Let `k` be uncountable and algebraically closed, let `C / k` have
finite transcendence degree, and let `x` be finitely many power series over `C`. Some embedding `φ`
of the field `C` in `k`, applied to the coefficients, keeps all polynomial relations over `k`
between them. -/
theorem MvPowerSeries.exists_specializesOver_map [IsAlgClosed k] [Uncountable k] [FinTrdeg k C]
    {ι : Type} [Finite ι] (x : ι → MvPowerSeries (Fin n) C) :
    ∃ φ : C →+* k, SpecializesOver k x (map φ ∘ x) := by
  -- Finitely many polynomials `P` generate the relations. Their coefficients lie in a countable
  -- field `k₀`, over which `k` has room for `C`.
  obtain ⟨P, generates⟩ := (RingHom.ker (MvPolynomial.aeval (R := k) x)).fg_of_isNoetherianRing
  let k₀ := Subfield.closure (⋃ p ∈ P, (p.coeffs : Set k))
  have : Countable k₀ :=
    Subfield.countable_closure (P.finite_toSet.biUnion fun p _ ↦ p.coeffs.finite_toSet).countable
  have infinite : .aleph0 ≤ Algebra.trdeg k₀ k := Algebra.aleph0_le_trdeg_of_uncountable ..
  have small : Algebra.trdeg k C ≤ Algebra.trdeg k₀ k := (trdeg_lt_aleph0 k C).le.trans infinite
  obtain ⟨φ⟩ : Nonempty (C →ₐ[k₀] k) := nonempty_algHom_of_trdeg_le <| by
    rw [← trdeg_add_eq k₀ k, Cardinal.add_eq_left infinite small]
  -- An embedding over `k₀` keeps the generators, as they are polynomials over `k₀`.
  suffices Ideal.span P ≤ RingHom.ker (MvPolynomial.aeval (mapAlgHom φ ∘ x)) from
    ⟨φ, fun q hq ↦ this (generates.ge hq)⟩
  refine Ideal.span_le.2 fun p hp ↦ ?_
  have relation : p.aeval x = 0 := generates.le (Ideal.subset_span hp)
  obtain ⟨p, rfl⟩ : p ∈ Set.range (MvPolynomial.map (algebraMap k₀ k)) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun c hc ↦
      ⟨⟨c, Subfield.subset_closure (Set.mem_biUnion hp hc)⟩, rfl⟩
  rw [MvPolynomial.aeval_map_algebraMap] at relation
  simpa [MvPolynomial.aeval_map_algebraMap] using
    SpecializesOver.algHom_comp x (mapAlgHom φ) p relation

/-- **An isolated base point can be specialised.** Let `k` be uncountable, algebraically closed and
of characteristic zero, and let `C / k` have finite transcendence degree. Let the generic point,
with the Taylor expansion `τ`, be isolated among the zeros of the sections of `Γ` of order `μ`, and
let the germs of the sections span `1` and the variables (`IsIsolatedOrigin`). Then
the same holds at a point over `k` where a given finite set `S` of functions is regular. -/
theorem AlgHom.exists_specialisation [CharZero k] [IsAlgClosed k] [Uncountable k]
    [Algebra.EssFiniteType k E] [FinTrdeg k C] {τ : E →ₐ[k] MvPowerSeries (Fin n) C}
    (isolated : IsIsolatedOrigin (τ.sectionGerms Γ) μ) {S : Set E} (finite : S.Finite) :
    ∃ (A : Subalgebra k E) (σ : A →ₐ[k] MvPowerSeries (Fin n) k),
      S ⊆ A ∧ IsIsolatedOrigin (σ.sectionGerms Γ) μ := by
  -- Let `G` consist of `S` and generators `b` of the sections. On `G` let `σ` be `τ` followed by
  -- `θ`, which applies a very general embedding `φ` to the coefficients.
  obtain ⟨b, spans⟩ : Γ.sections.FG := .of_finite
  let G := S ∪ b
  have := (finite.union b.finite_toSet).to_subtype
  obtain ⟨φ, keeps⟩ := exists_specializesOver_map (k := k) (τ ∘ ((↑) : G → E))
  let θ : MvPowerSeries (Fin n) C →+* MvPowerSeries (Fin n) k := map φ
  obtain ⟨σ, value : ∀ g : G, σ _ = θ (τ g)⟩ :=
    ((SpecializesOver.algHom_comp _ τ).trans keeps).exists_algHom
  -- The series `V` that `θ` takes to germs of sections include the expansions of all sections.
  let θ' : _ →ₛₗ[φ] _ := { θ with map_smul' := by simp [θ, smul_eq_C_mul] }
  let V := (σ.sectionGerms Γ).comap θ'
  have generators (f) (hf : f ∈ b) : τ f ∈ V :=
    Submodule.subset_span ⟨_, spans.le (Submodule.subset_span hf), value ⟨f, .inr hf⟩⟩
  have sections : Γ.sections ≤ (V.restrictScalars k).comap τ.toLinearMap :=
    spans.ge.trans (Submodule.span_le.2 generators)
  have germs : τ.sectionGerms Γ ≤ V := Submodule.span_le.2 (Set.image_subset_iff.2 sections)
  exact ⟨_, σ, fun f hf ↦ Algebra.subset_adjoin (by simp [G, hf]), isolated.map φ germs⟩

/-! ### Points over `k` -/

/-- Let `E / k` have transcendence degree at most `n`, and let `σ` map a subalgebra `A` to the power
series in `n` variables, with each variable in the image. Then the order of vanishing
extends to a real valuation `w` of `E`: on `A`, `w x ≤ exp (-m)` if and only if `σ x` has
order at least `m`. -/
theorem AlgHom.exists_realValuation {A : Subalgebra k E} (σ : A →ₐ[k] MvPowerSeries (Fin n) k)
    (trdeg_le : Algebra.trdeg k E ≤ n) (coordinate : ∀ i, X i ∈ σ.range) :
    ∃ w : RealValuation k E,
      ∀ (x : A) (m : ℕ), w.1 x ≤ Real.exp (-m) ↔ σ x ∈ idealOfVars _ k ^ m := by
  have injective : Function.Injective σ := by
    -- The image has `n` independent elements, and the source has transcendence degree at most `n`.
    have le : Algebra.trdeg k A ≤ n :=
      (trdeg_le_of_injective A.val Subtype.val_injective).trans trdeg_le
    exact σ.injective_of_algebraicIndependent (algebraicIndependent_C_add_X 0)
      (by simpa using coordinate) (by simpa using le)
  obtain ⟨u, u_supp, hu⟩ := exists_valuation_le_exp_neg_iff_mem_pow (Fin n) k
  have support : (u.comap σ.toRingHom).supp = ⊥ := by
    rw [u.comap_supp, u_supp, Ideal.comap_bot_of_injective σ.toRingHom injective]
  -- So the order extends to the fraction field of `A`, and then to `E`.
  obtain ⟨v, hv⟩ := Valuation.exists_comap_eq_of_isFractionRing (FractionRing A) _ support
  let := FractionRing.liftAlgebra A E
  obtain ⟨w, rfl⟩ := exists_valuation_comap_eq E v
  have value (x : A) : w x = u (σ x) := by simpa [RingHom.algebraMap_toAlgebra] using congr($hv x)
  have constant (c) : w (algebraMap k A c) ≤ 1 := (value _).trans_le (by simpa using (hu _ 0).2)
  exact ⟨⟨w, .of_le_one _ constant⟩, fun x ↦ by simpa only [value] using hu (σ x)⟩

namespace FunctionField

variable [CharZero k] [HasDimension k E n] {A : Subalgebra k E}
  {σ : A →ₐ[k] MvPowerSeries (Fin n) k} {X : CartierBDivisor k E}

/-- **A zero imposes independent conditions.** Let `k` have characteristic zero, let `σ` be the
Taylor expansion at a point over `k`, and let `J` be a space of series of finite codimension, such
as the series with the jet zero. Let the sections of `Λ` span the series modulo `J`, and let those
of `X ≤ Λ` lie in `J`. Then `X` has fewer sections than `Λ` by at least the codimension of `J`. -/
theorem ell_add_finrank_le_of_codisjoint {J : Submodule k (MvPowerSeries (Fin n) k)}
    [Module.Finite k (_ ⧸ J)] (spans : Codisjoint (σ.sectionGerms Λ) J) (le : X ≤ Λ)
    (zero : ∀ a : A, ↑a ∈ X.sections → σ a ∈ J) : X.ell + finrank k (_ ⧸ J) ≤ Λ.ell := by
  -- The germs of the regular sections of `Λ` span modulo `J`. So each class `P` modulo `J` is the
  -- class of such a section `π P`.
  let V := Λ.sections.comap A.val.toLinearMap
  let j := J.mkQ ∘ₗ σ.toLinearMap ∘ₗ V.subtype
  have onto : j.range = ⊤ := by
    rwa [LinearMap.range_comp, LinearMap.range_comp, V.range_subtype, J.map_mkQ_eq_top, sup_comm,
      ← (V.map _).span_eq, ← codisjoint_iff]
  obtain ⟨π, inverse : j ∘ₗ π = .id⟩ := j.exists_rightInverse_of_surjective onto
  -- The sections `f` of `X` have the class zero, so `φ (f, P) = f + π P` is injective.
  let φ := (X.sections.subtype.coprod (A.val.toLinearMap ∘ₗ V.subtype ∘ₗ π)).codRestrict _
    fun (f, P) ↦ add_mem (sections_mono le f.2) (π P).2
  have injective : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun (f, P) eq ↦ by
    have opposite : ((π P).1 : E) = -f := eq_neg_of_add_eq_zero_right congr(($eq).1)
    have high : σ (π P) ∈ J := zero _ (by simp [opposite])
    obtain rfl : P = 0 := congr($inverse P).symm.trans ((Submodule.Quotient.mk_eq_zero J).2 high)
    simpa using opposite
  exact finrank_prod.ge.trans (φ.finrank_le_finrank_of_injective injective)

/-- **A zero at an isolated base point lowers the volume.** Let `k` have characteristic zero, and
let a point over `k` be isolated among the zeros of the sections of `Λ` of order `μ > 0`, where the
germs of the sections of `Λ` span `1` and the variables (`IsIsolatedOrigin`). Let
`X ≤ Λ`, and let the sections of each `l X` vanish there to order `l μ`. Then
`vol X + μⁿ ≤ vol Λ`. -/
theorem volume_add_pow_le_of_isIsolatedOrigin (isolated : IsIsolatedOrigin (σ.sectionGerms Λ) μ)
    (pos : 0 < μ) (le : X ≤ Λ)
    (zero : ∀ (l : ℕ) (a : A), ↑a ∈ (l • X).sections → σ a ∈ idealOfVars _ k ^ (l * μ)) :
    X.volume + μ ^ n ≤ Λ.volume := by
  -- By `exists_codisjoint_pow`, `(N + l) Λ` has at least `(l μ)ⁿ / n!` more sections than
  -- `(N + l) X`, whose sections vanish to order `(N + l) μ ≥ l μ`. The shift `N` disappears in the
  -- limit.
  obtain ⟨N, powers⟩ := isolated.exists_codisjoint_pow
  refine volume_add_le_of_ell (A := N • X) (B := N • Λ) fun l hl ↦ ?_
  have independent := ell_add_finrank_le_of_codisjoint (Λ := (N + l) • Λ)
    ((powers l).mono_left (σ.sectionGerms_pow_le ..)) (nsmul_le_nsmul_right le _)
    fun a mem ↦ Ideal.pow_le_pow_right (by grw [← le_add_self]) (zero (N + l) a mem)
  -- The jets below degree `l μ = m + 1` have the dimension `(m + n).choose n ≥ (m + 1)ⁿ / n!`.
  obtain ⟨m, hm⟩ : ∃ m, l * μ = m + 1 := Nat.exists_eq_add_one.2 (by positivity)
  have more : n.factorial * ((N + l) • X).ell + (l * μ) ^ n ≤
      n.factorial * ((N + l) • Λ).ell := by
    grw [← independent, mul_add, hm, finrank_quotient_idealOfVars_pow, Fintype.card_fin,
      Nat.succ_pow_le_factorial_mul_choose]
  norm_cast
  rwa [← add_nsmul, ← add_nsmul, add_comm l, ← mul_pow, mul_comm μ]

/-- **A zero at a general point lowers the volume.** Let `E / k` be a function field of dimension
`n` in characteristic zero. Let `Λ - Γ` be big, `μ > 0`, and let `B` be any b-divisor. A point over
`k` is given by a ring `A` of functions that are regular there and their Taylor expansion `σ` in `n`
variables. Call it general if `A` contains a certain finite set `S`; in the proof `B`, up to a
rational multiple of a principal divisor, then allows no pole at it.
Let a general point be isolated among the zeros of the sections of `Γ` of order `μ`, where the germs
of the sections of `Γ` span `1` and the variables (`IsIsolatedOrigin`). Let the
functions `g ≠ 0` in `A` vanish there; minus their hyperplane divisor `[g]` plays the part of the
exceptional divisor of the blow-up of the point. Then `vol X + μⁿ ≤ vol Λ` for each `X` below
both `Λ` and `B + μ [g]`. -/
theorem exists_finset_volume_add_pow_le (big : (Λ - Γ).IsBig) (pos : 0 < μ)
    (B : CartierBDivisor k E) :
    ∃ S : Finset E,
      -- a general point, isolated among the zeros of order `μ`
      ∀ ⦃A : Subalgebra k E⦄ (σ : A →ₐ[k] MvPowerSeries (Fin n) k),
        (S : Set E) ⊆ A → IsIsolatedOrigin (σ.sectionGerms Γ) μ →
      -- functions that vanish at the point
      ∀ ⦃α : Type⦄ [Fintype α] (g : α → A),
        (g · : α → E) ≠ 0 → (∀ b, constantCoeff (σ (g b)) = 0) →
      -- a divisor below `Λ` and `B + μ [g]`
      ∀ X ≤ Λ, X ≤ B + μ • hyperplaneDivisor k (g · : α → E) →
        X.volume + μ ^ n ≤ Λ.volume := by
  -- Add `P` to both divisors, so that `Λ + P ≥ Γ`. Let `S` consist of functions `y` with
  -- `B + P ≤ (y)`.
  classical
  obtain ⟨P, above, same⟩ := big.exists_nonneg_add
  rw [sub_add_eq_add_sub, sub_nonneg] at above
  obtain ⟨_, y, B_le⟩ := (B + P).exists_le_poleDivisor
  refine ⟨Finset.univ.image y, fun A σ subset isolated α _ g ne vanishes X le lower ↦ ?_⟩
  -- Let `v` be the order of vanishing at the point. There `[g]` has a coefficient `≤ -1`.
  have germs : σ.sectionGerms Γ ≤ σ.range.toSubmodule :=
    Submodule.span_le.2 (Set.image_subset_range ..)
  obtain ⟨v, order⟩ := σ.exists_realValuation HasDimension.trdeg_eq.le (germs <| isolated.X_mem ·)
  have no_pole : B v + P v ≤ 0 := (B_le v).trans <| poleDivisor_apply_le_iff.2
    ⟨le_rfl, fun j ↦ by simpa using order ⟨y j, subset (by simp)⟩ 0⟩
  have exceptional : hyperplaneDivisor k (g · : α → E) v ≤ -1 :=
    (hyperplaneDivisor_apply_le_iff ne).2 fun b ↦ by simpa [vanishes] using! order (g b) 1
  have zero : (X + P) v ≤ -μ := by
    grw [CartierBDivisor.add_apply, lower v, CartierBDivisor.add_apply, nsmul_apply, exceptional]
    linarith
  -- So the sections of `l (X + P)` vanish to order `l μ`.
  have high (l : ℕ) (a : A) (mem : ↑a ∈ (l • (X + P)).sections) : σ a ∈ idealOfVars _ k ^ (l * μ) :=
    (order a _).1 (by grw [mem v, nsmul_apply, zero, mul_neg, Nat.cast_mul])
  -- The point stays isolated for the larger divisor `Λ + P`.
  have more : σ.sectionGerms Γ ≤ σ.sectionGerms (Λ + P) :=
    Submodule.span_mono (Set.image_mono (Set.preimage_mono (sections_mono above)))
  simpa only [same] using volume_add_pow_le_of_isIsolatedOrigin (isolated.map (.id k) more) pos
    (add_le_add_left le P) high

end FunctionField

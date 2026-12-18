import Lib.Padic.Display.Isocrystal
import Lib.Padic.Dwork

/-!
# Extension of a Frobenius structure across a divisor

This file extends a Frobenius on a flat bundle from the locus where a function `g` is a unit to the
whole `p`-adic completion `R̂`. The ring `R` carries a Hodge chart: a flat bundle of Lie algebras
with a Hodge filtration. A *Frobenius structure* over an `R`-algebra is a lift of Frobenius with a
horizontal isomorphism of Lie algebras, after inverting `p`, from the pulled back bundle to the
bundle; its matrix must be a *display* `U μ(p)`, with `U` invertible over the algebra and `μ` the
Hodge cocharacter (`Chart.FrobeniusStructure`). The rings `R` and `S` are torsion free, and
`f : R → S` embeds `R / p` in `S / p`. The elements of `S` have *poles of polynomial order*: modulo
`p ^ m` they are fractions with denominator `g ^ P(m)`, for polynomials `P`.

Let `3 < p`. Let a Frobenius structure over `S` be given, and let the Taylor series of `g` be
nonzero at every point of characteristic `p`. Then some Frobenius structure over `R̂` agrees with it
up to parallel transport (`exists_frobeniusStructure`). Indeed `R̂` has a Frobenius lift `φ`, as the
coordinates are étale. Transport to `φ` is, modulo `p ^ m`, a polynomial of degree `O(m)` in the
increments, so the factor `U` of the transported matrix has poles of polynomial order too. By
Dwork's trick `U` and its inverse then have no poles. `New.Period.Display.FrobeniusStructure`
applies this to the ordinary locus.

Reference: Kedlaya, *Notes on isocrystals*, 2016, Thm 5.3, Rem 5.5; Bakker, Shankar, Tsimerman,
*Integral canonical models of exceptional Shimura varieties*, 2024 (arXiv 2405.12392), Prop 7.7.
-/

open Matrix

noncomputable section

variable {n dim p : ℕ} [Fact p.Prime] {H : MinusculeChevalleyLattice n dim} {R S A B : Type}
    [CommRing R]
  [CommRing S] [CommRing A] [CommRing B] [IsPadicRing p B]

local notation "R̂" => PadicCompletion p R

open RingHom in
/-- **Values on the polydisc have poles of polynomial order.** Let `3 < p`, and let `u` be a point
of the polydisc over a `p`-adic ring `B` whose coordinates `p δ i` are multiples of `p`. Let the
values of the constants come from `A`. If the `δ i` have poles of polynomial order along `g`, that
is, are fractions with denominator `g ^ P(m)` modulo `p ^ m`, so have all values of `u`. -/
theorem polydiscRing.mem_polynomialPoles {u : polydiscRing p _ R →+* B} (large : 3 < p)
    {f : A →+* B} {g : A} (start : ∀ r, u (algebraMap R _ r) ∈ f.range)
    {δ : Fin dim → B} (point : ∀ i, u (var p R i) = p * δ i)
    (mem : ∀ i, δ i ∈ f.polynomialPoles p g) (Z) : u Z ∈ f.polynomialPoles p g := by
  -- It is enough to write each value as `f a + p ∑ ε * t`, where the `t` are values again and the
  -- `ε` are the `δ i` and their products `δ i * δ j`.
  refine mem_polynomialPoles_of_eq_add_mul_sum (ε := Sum.elim δ fun q : _ × _ ↦ δ q.1 * δ q.2)
    (Sum.rec mem fun q ↦ mul_mem (mem q.1) (mem q.2)) (one_mem _) ?_ (Set.mem_range_self Z)
  rintro _ ⟨Z, rfl⟩
  -- Write `p (Z - G) = ∑ W i j * X i * X j` and `G - G(0) = ∑ V i * X i` with `G` over `R`.
  obtain ⟨G, square⟩ := exists_mul_sub_mem_sq large Z
  rw [sq, Ideal.span_mul_span, ← Set.image2_mul, Set.image2_range] at square
  obtain ⟨W, quadratic⟩ := Ideal.mem_span_range_iff_exists_fun.1 square
  obtain ⟨V, linear⟩ := Ideal.mem_span_range_iff_exists_fun.1 (algebraMap_sub_mem G)
  -- Evaluate at `X i = p δ i` and cancel `p`.
  obtain ⟨c, constant⟩ := start G.constantCoeff
  replace quadratic : p * (p * ∑ q : _ × _, δ q.1 * δ q.2 * u (W q)) =
      p * (u Z - u (algebraMap _ _ G)) := by
    simpa [point, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using congr(u $quadratic)
  replace linear : p * ∑ i, δ i * u (V i) = u (algebraMap _ _ G) - f c := by
    simpa [point, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm, constant] using
      congr(u $linear)
  refine ⟨c, u ∘ Sum.elim V W, fun _ ↦ Set.mem_range_self _, ?_⟩
  simp only [Fintype.sum_sum_type, Function.comp, Sum.elim_inl, Sum.elim_inr]
  linear_combination -linear - (IsRegular.natCast p).left quadratic

local notation "μₚ" => H.cocharacterAtPrime p H.μ

section

variable {j : A →+* B} (saturated : j.IsInjectiveMod p) {g : A}
include saturated

local notation "𝓟" => j.polynomialPoles p g

open polydiscRing in
/-- **Parallel transport has poles of polynomial order.** Let `3 < p`. Let `B` be a `p`-adic ring
(torsion free and complete), let `j : A → B` be injective modulo `p`, and let `𝓟 ⊆ B` be the ring of
the elements with poles of polynomial order along `g`. Let `y` be a framed point over `𝓟` (a point
with a trivialisation of the fibre over `𝓟 ⊗ ℚ`) whose frame is a display, and let `x : R → A` be
congruent to its point modulo `p`. Although `𝓟` is not complete, `y` is parallel to `x` with a frame
`V μ(p)`, where `μ` is the Hodge cocharacter and `V` is invertible over `𝓟`. -/
theorem MinusculeChevalleyLattice.Chart.exists_isParallelTransport_polynomialPoles
    (a : H.Chart p R) (large : 3 < p) {y : Framed n R 𝓟} (display : H.IsDisplay p 𝓟 y.h)
    {x : R →+* A} (congr : ∀ r, ↑p ∣ (y.x r).1 - j (x r)) :
    ∃ V ∈ (𝓟).generalLinear (Fin n),
      a.IsParallelTransport (y.map (𝓟).subtype) ((V.rationalize * μₚ) • .map ⟨x, 1⟩ j) := by
  -- Over `B` a point `u` of the polydisc joins `x` to `y`. Its coordinates are `p δ` with `δ` in
  -- `𝓟`, so all its values lie in `𝓟`.
  obtain ⟨_, u, -, start, stop⟩ := a.exists_isParallelTransport (y := .map ⟨x, 1⟩ j)
    (x := (𝓟).subtype.comp y.x) fun r ↦ Ideal.mem_span_singleton.2 (congr r)
  replace start (r) : u (algebraMap R _ r) = j (x r) := congr($start r)
  replace stop (r) : u (a.expansion p r) = y.x r := congr(($stop).x r).symm
  choose δ δ_eq using fun i ↦ congr (a.coord i)
  have poles (i) : δ i ∈ 𝓟 := saturated.mem_polynomialPoles_of_pow_mul (k := 1)
    (by simp [← δ_eq, sub_mem, RingHom.apply_mem_polynomialPoles])
  have point (i) : u (var p R i) = p * δ i := by simp [← δ_eq, ← start, ← stop]
  have values (Z) : u Z ∈ 𝓟 := mem_polynomialPoles large (by simp [start]) point poles Z
  -- So `u` is a point `u'` over `𝓟`, and it joins `y` to its origin with the frame `y.h u'(Z)`.
  let u' := u.codRestrict 𝓟 values
  have small : vars p _ R ≤ (Ideal.span {(p : 𝓟)}).comap u' := vars_le_comap_iff.2 fun i ↦
    Ideal.mem_span_singleton.2 ⟨⟨δ i, poles i⟩, Subtype.ext (point i)⟩
  let z : Framed n R 𝓟 := ⟨u'.comp (algebraMap R _), y.h * (a.fundamental.map u').rationalize⟩
  have moved : a.IsParallelTransport z y :=
    ⟨u', small, rfl, Framed.ext (RingHom.ext (Subtype.ext <| stop ·)).symm (by simp [z])⟩
  -- Transport keeps displays.
  have : IsAddTorsionFree 𝓟 := Subtype.val_injective.isAddTorsionFree (𝓟).subtype.toAddMonoidHom
  obtain ⟨V, frame⟩ : H.IsDisplay p 𝓟 z.h := isDisplay_of_isParallelTransport moved display
  have image : z.map (𝓟).subtype = ((V.map (𝓟).subtype).rationalize * μₚ) • .map ⟨x, 1⟩ j :=
    Framed.ext (RingHom.ext start) (by simp [frame])
  exact ⟨_, Subring.map_subtype_mem_generalLinear V, image ▸ (moved.map (𝓟).subtype).symm⟩

local notation "ι" => MvPowerSeries.map (σ := Fin dim) (algebraMap B (Rationalization B))

open MvPowerSeries in
/-- **A Frobenius matrix with poles of polynomial order has no pole at the origin.** Let `j : A → B`
be a map of `p`-adic rings that is injective modulo `p`, let `z` be a framed point over `A⟦X⟧`, and
let `Φ` extend `ψ` by `X ↦ X ^ p`. Let `V μ(p)` be a Frobenius matrix over `B⟦X⟧`: an isomorphism
from the bundle along `Φ z` to the bundle along `z` that keeps the flat frame. Let `V` and `V⁻¹`
have poles of polynomial order along a series `g` that stays nonzero under each map from `A` to a
field of characteristic `p`. Then `V(0)` is invertible over `A`. -/
theorem FlatChart.exists_map_eq_map_constantCoeff [IsPadicRing p A] {a : FlatChart n dim p R}
    {ψ : A →+* A} {z : Framed n R (MvPowerSeries (Fin dim) A)}
    {V : GL (Fin n) (MvPowerSeries (Fin dim) B)}
    (flat : a.flatFrame (((V.rationalize * μₚ) • (z.map (frobenius p ψ)).map (map j)).map ι) =
      a.flatFrame ((z.map (map j)).map ι)) {g}
    (ne : ∀ {k : Type} [Field k] (π : A →+* k), (p : k) = 0 → map π g ≠ 0)
    (poles : V ∈ ((map j).polynomialPoles p g).generalLinear _) :
    ∃ U : GL (Fin n) A, U.map j = V.map constantCoeff := by
  -- Let `Y` be the flat frame of `z` over `A ⊗ ℚ`. The map `Φ` carries it to that of `Φ z`.
  let K := Rationalization A
  let κ := map (σ := Fin dim) (algebraMap A K)
  let ĵ := map (σ := Fin dim) (j.rationalize : K →+* _)
  let Φ := frobenius (σ := Fin dim) p (ψ.rationalize : K →+* K)
  let Y := a.flatFrame (z.map κ)
  have twist : Y.map Φ = a.flatFrame ((z.map (frobenius p ψ)).map κ) := by
    rw [map_flatFrame _ (by simp [Φ, constantCoeff_frobenius]), Framed.map_map, Framed.map_map,
      frobenius_comp_map (RingHom.ext ψ.rationalize_algebraMap)]
  -- So `Y V = V(0) μ(p) Φ(Y) μ(p)⁻¹`, and Dwork's trick applies, as `μ(p)` is constant.
  let V₀ := V.map ((C (σ := Fin dim)).comp constantCoeff)
  have origin : (V.map ι).map (C.comp constantCoeff) = V₀.map ι :=
    GeneralLinearGroup.ext (by simp [V₀])
  have eq : Y.map ĵ = V₀.map ι * (μₚ * Y.map Φ * μₚ⁻¹).map ĵ * V⁻¹.map ι := by
    rw [Framed.map_smul, flatFrame_smul, ← map_flatFrame_map (F := K),
      ← map_flatFrame_map (F := K), ← twist] at flat
    simpa [← origin, mul_assoc] using flat.symm
  exact saturated.exists_map_eq_map_constantCoeff (μ := μₚ) ne (map_constantCoeff_flatFrame _)
    (by rwa [H.map_cocharacterAtPrime]) poles

end

/-- The `p`-adic completion of a ring with étale coordinates has a Frobenius lift. -/
theorem EtaleChart.exists_isFrobeniusLift [IsAddTorsionFree R] (a : EtaleChart dim R) :
    ∃ φ : R̂ →+* R̂, φ.IsFrobeniusLift p := by
  by_cases unit : IsUnit (p : R̂)
  · -- The completion is zero.
    exact ⟨.id _, fun _ ↦ unit.dvd⟩
  -- Lift the `p`-th power map modulo `p` to `φ₀ : R → R̂`, and extend `φ₀` to `R̂`.
  have := CharP.quotient R̂ p unit
  let π := Ideal.Quotient.mk (Ideal.span {(p : R̂)})
  let x := (frobenius _ p).comp (π.comp (algebraMap R R̂))
  have : IsAdicComplete (RingHom.ker π) R̂ := by
    rw [Ideal.mk_ker]
    infer_instance
  obtain ⟨φ₀, lifts : π.comp φ₀ = x⟩ := a.exists_lift x Ideal.Quotient.mk_surjective
  refine ⟨φ₀.extendToCompletion p, fun b ↦ ?_⟩
  -- Modulo `p` each element comes from `R`, where the congruence holds by the choice of `φ₀`.
  obtain ⟨r, c, rfl⟩ := b.exists_add_mul_eq
  have power : π (φ₀ r) = π (algebraMap R R̂ r) ^ p := congr($lifts r)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  simpa [π] using power

variable [IsAddTorsionFree S] {g : R}

local notation "Ŝ" => PadicCompletion p S

/-- If `f : R → S` is injective modulo `p`, so is the map `R̂ → Ŝ` that it induces on the `p`-adic
completions. -/
theorem RingHom.IsInjectiveMod.completion {f : R →+* S} (saturated : f.IsInjectiveMod p) :
    (((algebraMap S Ŝ).comp f).extendToCompletion p).IsInjectiveMod p := by
  intro b dvd
  obtain ⟨r, c, rfl⟩ := b.exists_add_mul_eq
  have source : ↑p ∣ r := saturated r
    (PadicCompletion.isInjectiveMod p S _ (by simpa [dvd_add_left] using dvd))
  simpa [dvd_add_left] using map_dvd (algebraMap R R̂) source

namespace MinusculeChevalleyLattice.Chart.FrobeniusStructure

open FlatChart
open MvPowerSeries hiding map_injective

variable {a : H.Chart p R} {f : R →+* S} (Fr : a.FrobeniusStructure f)

local notation "f̂" => RingHom.extendToCompletion p (RingHom.comp (algebraMap S Ŝ) f)

local notation "κ" => MvPowerSeries.map (σ := Fin dim) (algebraMap Ŝ (Rationalization Ŝ))

/-- **The flat frame of Frobenius.** Let `η = Fr.frob` be a lift of Frobenius `R → S` with its
matrix on the bundle. The Taylor expansion of the chart extends to a map `e : S → Ŝ⟦X⟧`, such that
each framed point `ζ` that is parallel modulo `p` to the base change of `η` along `e` has the same
flat frame as the Taylor expansion itself. -/
theorem exists_taylor_flatFrame_eq : ∃ e : S →+* MvPowerSeries (Fin dim) Ŝ,
    constantCoeff.comp e = algebraMap S Ŝ ∧ e.comp f = (map f̂).comp (a.taylor (algebraMap R R̂)) ∧
      ∀ {ζ}, a.IsParallelTransport (Fr.frob.map e) ζ →
        a.flatFrame (ζ.map κ) = a.flatFrame (.map ⟨e.comp f, 1⟩ κ) := by
  -- As `η` is horizontal, it has this flat frame along a Taylor expansion `τ` of `S`. Base change
  -- and parallel transport modulo `p` keep the equality.
  obtain ⟨τ, origin, restriction, same⟩ := Fr.isHorizontal
  let j := MvPowerSeries.map (σ := Fin dim) (algebraMap S Ŝ)
  have flat : a.flatFrame (((Fr.frob.map τ).map j).map κ) =
      a.flatFrame (((Framed.map ⟨f, 1⟩ τ).map j).map κ) := by
    rw [← map_flatFrame_map, ← map_flatFrame_map, same]
  refine ⟨j.comp τ, RingHom.ext (by simp [j, origin]),
    by simp [j, RingHom.comp_assoc, restriction, a.map_comp_taylor], fun moved ↦ ?_⟩
  rw [moved.flatFrame_eq]
  simpa [Framed.map, RingHom.comp_assoc] using flat

variable [IsAddTorsionFree R]

/-- **Horizontality descends from `Ŝ` to `R̂`.** Let `R̂ → Ŝ` be injective, and let `η = Fr.frob`
be a lift of Frobenius `R → S` with its matrix on the bundle. Let the point `φ₀ : R → R̂` with the
matrix `Φ` be parallel to `η` over `Ŝ`. Then `Φ`, as an isomorphism from the pullback of the bundle
along `φ₀` to the bundle, respects the connections (`IsHorizontal`). -/
theorem isHorizontal_of_isParallelTransport (injective : Function.Injective f̂) {φ₀ : R →+* R̂}
    {Φ : GL (Fin n) (Rationalization R̂)}
    (moved : a.IsParallelTransport (Fr.frob.map (algebraMap S Ŝ)) (.map ⟨φ₀, Φ⟩ f̂)) :
    a.IsHorizontal a.toFlatChart (algebraMap R R̂) ⟨φ₀, Φ⟩ := by
  -- The Taylor expansion of the chart extends to `τ` on `R̂`, to `e` on `S` and to `t` on `Ŝ`.
  let τ := (a.taylor (algebraMap R R̂)).extendToCompletion p
  obtain ⟨e, -, above, horizontal⟩ := Fr.exists_taylor_flatFrame_eq
  let t := e.extendToCompletion p
  have square : t.comp f̂ = (map f̂).comp τ := PadicCompletion.ringHom_ext <| by
    simpa [t, τ, RingHom.ext_iff] using above
  have origin : constantCoeff.comp τ = .id R̂ :=
    PadicCompletion.ringHom_ext (RingHom.ext (by simp [τ]))
  -- Along `t` the point `(φ₀, Φ)` is parallel to `η`, so the two flat frames agree over `Ŝ`.
  -- They descend to `R̂`, as `f̂` is injective.
  have parallel : a.IsParallelTransport (Fr.frob.map e) (.map ⟨φ₀, Φ⟩ (t.comp f̂)) := by
    simpa [t] using moved.map t
  have flat : a.flatFrame (((Framed.map ⟨φ₀, Φ⟩ τ).map (map f̂)).map κ) =
      a.flatFrame (((Framed.map ⟨algebraMap R R̂, 1⟩ τ).map (map f̂)).map κ) := by
    simpa [square, above, Framed.map, τ, RingHom.comp_assoc] using horizontal parallel
  refine ⟨τ, RingHom.congr_fun origin, by simp [τ], GeneralLinearGroup.map_injective
    (MvPowerSeries.map_injective ((f̂).rationalize_injective injective)) ?_⟩
  rwa [map_flatFrame_map, map_flatFrame_map]

variable (saturated : f.IsInjectiveMod p) (poles : ∀ b, b ∈ f.polynomialPoles p g)
  (ne : ∀ {k : Type} [Field k] (x : R →+* k), (p : k) = 0 → a.taylor x g ≠ 0) (large : 3 < p)
include saturated poles ne large

/-- **The transported Frobenius has no poles.** Let `3 < p`. Let `f : R → S` be a map of
torsion-free rings that is injective modulo `p`, and for some `g ∈ R` let the elements of `S` be
fractions with denominator `g ^ P(m)` modulo `p ^ m`, for polynomials `P`. Let `η = Fr.frob` be a
lift of Frobenius `R → S` with its matrix on the bundle. Let the Taylor series of `g` be nonzero at
every point of characteristic `p`, and let `φ` be a Frobenius lift on the `p`-adic completion `R̂`.
Over the completion `Ŝ`, parallel transport from `η` to `φ` gives a display over `R̂`: a matrix
`U μ(p)`, where `μ` is the Hodge cocharacter and `U` is invertible over `R̂`. -/
theorem exists_isDisplay_and_isParallelTransport {φ : R̂ →+* R̂} (hφ : φ.IsFrobeniusLift p) :
    ∃ b, H.IsDisplay p R̂ b ∧
      a.IsParallelTransport (Fr.frob.map (algebraMap S Ŝ))
        (.map ⟨φ.comp (algebraMap R R̂), b⟩ f̂) := by
  -- Transport `η` not at the point itself but on its formal neighbourhood. Let `τ` be the Taylor
  -- expansion over `R̂`, `j` the map to series over `Ŝ`, and `e` the extension of `j ∘ τ` to `S`.
  let τ := a.taylor (algebraMap R R̂)
  let j := MvPowerSeries.map (σ := Fin dim) f̂
  have series : j.IsInjectiveMod p := fun b ↦ by
    simp only [← map_natCast C p, C_dvd_iff_forall_dvd_coeff]
    exact forall_imp fun I ↦ saturated.completion _
  obtain ⟨e, source, above : e.comp f = j.comp τ, horizontal⟩ := Fr.exists_taylor_flatFrame_eq
  replace poles (b) : e b ∈ j.polynomialPoles p (τ g) :=
    RingHom.map_mem_polynomialPoles above (poles b)
  -- Let `Φ` extend `φ` by `X ↦ X ^ p`. Both `Φ ∘ τ` and `η` lift Frobenius, so they agree modulo
  -- `p`, and `η` is parallel to `Φ ∘ τ` with a matrix `V μ(p)` that has poles of polynomial order.
  let Φ := frobenius (σ := Fin dim) p φ
  have Φ_lift : Φ.IsFrobeniusLift p := isFrobeniusLift_frobenius hφ
  have congr (r) : ↑p ∣ e (Fr.frob.x r) - j (Φ (τ r)) := by
    have first : ↑p ∣ e (Fr.frob.x r) - j (τ r) ^ p := by
      simpa [← e.comp_apply f, above] using map_dvd e (Fr.dvd_sub_pow r)
    have second : ↑p ∣ j (Φ (τ r)) - j (τ r) ^ p := by simpa using map_dvd j (Φ_lift (τ r))
    simpa using first.sub second
  let e' := e.codRestrict _ poles
  obtain ⟨V, V_mem, moved⟩ := a.exists_isParallelTransport_polynomialPoles series large
    (y := Fr.frob.map e') (x := Φ.comp τ) (Fr.isDisplay.map e') congr
  set ζ : Framed n R _ := (V.rationalize * μₚ) • .map ⟨Φ.comp τ, 1⟩ j
  replace moved : a.IsParallelTransport (Fr.frob.map e) ζ := by rwa [Framed.map_map] at moved
  -- The matrix of `η` is horizontal, and so is parallel transport. So `V(0)` has no poles.
  have flat : a.flatFrame (ζ.map κ) = a.flatFrame ((Framed.map ⟨τ, 1⟩ j).map κ) := by
    simpa [Framed.map, above] using horizontal moved
  obtain ⟨U, origin : U.map f̂ = V.map constantCoeff⟩ :=
    exists_map_eq_map_constantCoeff saturated.completion (ψ := φ) (z := ⟨τ, 1⟩)
      (by simpa [ζ, Framed.map] using flat) (fun π ↦ ne (π.comp (algebraMap R R̂))) V_mem
  -- At the origin `e` is the map to the completion, and `Φ ∘ τ` is the restriction `φ₀` of `φ`.
  set φ₀ := φ.comp (algebraMap R R̂)
  have target : (constantCoeff.comp j).comp (Φ.comp τ) = (f̂).comp φ₀ :=
    RingHom.ext (by simp [j, Φ, τ, φ₀, constantCoeff_frobenius])
  have value : ζ.map constantCoeff = .map ⟨φ₀, U.rationalize * μₚ⟩ f̂ :=
    Framed.ext target (by simp [ζ, origin])
  exact ⟨_, ⟨U, rfl⟩, by simpa only [Framed.map_map, source, value] using moved.map constantCoeff⟩

/-- **Frobenius extends from the locus where `g` is a unit.** Let `3 < p`. Let `f : R → S` be a map
of torsion-free rings that is injective modulo `p`, let the elements of `S` have poles of polynomial
order along `g`, and let `Fr` be a Frobenius structure over `S`. Suppose that the Taylor series of
`g` is nonzero at every point of characteristic `p`. Then the bundle has a Frobenius structure `Fr'`
over `R̂` that agrees with `Fr` over `Ŝ` up to parallel transport: the image under `Fr'` of the
point `R → Ŝ` is parallel modulo `p` to the lift of Frobenius of `Fr` with its matrix. -/
theorem exists_frobeniusStructure : ∃ Fr' : a.FrobeniusStructure (algebraMap R R̂),
    a.IsParallelTransport (Fr'.image (.map ⟨f, 1⟩ (algebraMap S Ŝ)))
      (Fr.frob.map (algebraMap S Ŝ)) := by
  -- Transport `Fr.frob` to a lift `φ₀ : R → R̂` of Frobenius. The new matrix `Φ` is a display,
  -- is horizontal and preserves the brackets, as the old one does.
  obtain ⟨φ, hφ⟩ := a.exists_isFrobeniusLift (p := p)
  obtain ⟨Φ, display, moved⟩ :=
    Fr.exists_isDisplay_and_isParallelTransport saturated poles ne large hφ
  set φ₀ := φ.comp (algebraMap R R̂)
  have brackets : a.bracket (.map ⟨φ₀, Φ⟩ f̂) = a.bracket (.map ⟨f, 1⟩ (algebraMap S Ŝ)) := by
    rw [a.bracket_eq moved, bracket_map, Fr.bracket_eq, ← bracket_map]
  have injective : Function.Injective f̂ := saturated.completion.injective
  let Fr' : a.FrobeniusStructure (algebraMap R R̂) :=
    { frob := ⟨φ₀, Φ⟩
      bracket_eq := StructureConstants.map_injective ((f̂).rationalize_injective injective)
        (by simpa [← bracket_map, Framed.map] using brackets)
      isDisplay := display
      dvd_sub_pow _ := hφ _
      isHorizontal := Fr.isHorizontal_of_isParallelTransport injective moved }
  exact ⟨Fr', by simpa [image, Fr'] using moved.symm⟩

end MinusculeChevalleyLattice.Chart.FrobeniusStructure


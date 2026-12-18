import New.Period.Display.DeRhamBundle

/-!
# Hecke translates of points with a basis of de Rham cohomology

A quasi-isogeny `A → A'` of abelian varieties relates two points of a moduli space and identifies
their de Rham cohomology. This file defines that relation on a Shimura variety with no moduli
interpretation; isogenies modulo `p` are built from it.

Let `T` be the tower of all levels, `v` a place above a large split prime `p` of good reduction, and
`c`, `c'` affine charts of the integral model that trivialise the adjoint de Rham bundle. A *framed
point* is a point of a chart over a ring `A` with a basis of the fibre over `A ⊗ ℚ`. A *symmetry*
`ψ` is a Hecke map times a deck transformation. It moves points `ξ ↦ ξ ψ` of `T` and identifies the
fibres at `ξ` and `ξ ψ`, by the *gauge matrix* in the bases of the charts. The point `y'` is a
Hecke translate of `y`, or `ψ` *links* them (`IsHeckeTranslate`), when one map on a ring of
functions gives `y`, the translate of `y'` and the quotient of the bases. Over an algebraically
closed field of characteristic zero `y` and `y'` are then the images of some `ξ` and of `ξ ψ`
(`IsHeckeTranslateAt`).

Main result, known (`IsHeckeTranslate.exists_isParallelTransport`): over a ring such as `ℂ⟦X⟧` a
link follows each parallel transport of its source. Links also keep bracket and filtration and
specialise. Over a domain of characteristic zero they compose up to `inertiaGroup`, the Galois group
of `T` over the charts, as `y` determines `ξ` only up to that group. The two projections of the
graph of `ψ`, with bases `1` and the inverse gauge matrix, form a *universal pair* (`HasGaugeIn`),
whose values (`IsValue`) are links. `FrobeniusStructure`, `Spreading` and `Crystalline.PeriodPoint`
use the file.
-/

open Matrix MulSemiringAction Pointwise

noncomputable section

namespace HermitianDatum.CongruenceTower.DeRhamPrime.Chart

open CongruenceTower.FunctionField AffineChart

variable {n m : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} [T.GoodReduction v] {e : T.DeRhamPrime v m}
  {c c' c'' : e.Chart} {ψ ψ' ι : T.Symmetry} {S : Subring T.FunctionField} {k : ℕ}
  {A F B E : Type} [CommRing A] [CommRing F] [Algebra A F] [Algebra ℚ F] [IsRationalization A F]
  [CommRing B] [CommRing E] [Algebra B E] [Algebra ℚ E] [IsRationalization B E]
  {Ω : Type} [Field Ω] [CharZero Ω] {ξ : T.Point Ω}

/-! ### The universal pair -/

local notation "μₚ" => e.hodge.cocharacterAtPrime p e.hodge.μ

variable (c c' ψ S k) in
/-- The ring `S` of functions on the tower contains the functions of `c`, the translates by `ψ` of
the functions of `c'` and the Taylor coefficients of its elements, and `ψ` is étale over `S` up to
`p ^ k`. So its spectrum maps to both charts, as a piece of the Hecke correspondence of `ψ`, and `S`
contains the entries of `μ(p) ^ k` times the gauge matrix (`divided`). An example with `k = 0` is
the ring of the whole correspondence (`hasGaugeIn_functions_sup`); for a lift of Frobenius `k` is
one. -/
structure HasGaugeIn : Prop where
  /-- The functions of the first chart lie in `S`. -/
  le : c.ring ≤ S
  /-- The translates by `ψ` of the functions of the second chart lie in `S`. -/
  smul_mem : ∀ a ∈ c'.ring, ψ • a ∈ S
  /-- The Taylor coefficients of an element of `S`, in the coordinates of the first chart, lie in
  `S`. -/
  coeff_taylor_mem : ∀ a ∈ S, ∀ α, (taylor c.J a).coeff α ∈ S
  /-- The Jacobian matrix of `ψ` is `p ^ k` times an invertible matrix over `S`. -/
  exists_jacobian_eq : ∃ U ∈ S.generalLinear (Fin D.dim), jacobian c.J c'.J ψ = p ^ k • U.1

namespace HasGaugeIn

variable (h : c.HasGaugeIn c' ψ S k)

/-- The first point of the universal pair: the inclusion of the first chart in `S`, with the trivial
frame. -/
abbrev source : Framed m c.ring S := ⟨Subring.inclusion h.le, 1⟩

/-- A value of the first point, with the frame of `y`, is `y`. -/
theorem smul_map_source {y : Framed m c.ring A} {ℓ : S →+* A} (below : ℓ.comp h.source.x = y.x) :
    y.h • h.source.map ℓ = y :=
  Framed.ext below (by simp)

include h in
/-- **The Jacobian matrix bounds the denominators** of the gauge matrix `G`: as it is `p ^ k` times
an invertible matrix over `S`, the matrix `μ(p) ^ k G` has entries in `S`. -/
theorem pow_mul_gauge_mem : (μₚ ^ k * c.gauge c' ψ).1 ∈ S.matrix := fun a b ↦ by
  -- Let `q = p ^ k`, and let `F r` be the set of rows `w` with `q ^ (r - 1) w` defined over `S`.
  obtain ⟨U, ⟨hU, hU'⟩, eq⟩ := h.exists_jacobian_eq
  have stable (a ha) : ∀ i, gradient c.J i a ∈ S := gradient_mem (h.coeff_taylor_mem a ha)
  let q : ℚ := p ^ k
  have ne : q ≠ 0 := NeZero.ne _
  replace eq : jacobian c.J c'.J ψ = q • U.1 := by simp [eq, q, ← Nat.cast_smul_eq_nsmul ℚ]
  let F (r : ℕ) := (AddSubmonoid.pi .univ fun _ : Fin m ↦ S.toAddSubmonoid).comap
    (DistribSMul.toAddMonoidHom _ (q ^ (r - 1 : ℤ)))
  have mem_iff (r w) : w ∈ F r ↔ ∀ j, (q ^ (r - 1 : ℤ) • w) j ∈ S := by
    simp [F, AddSubmonoid.mem_pi]
  -- The translated gradients are divisible by `q`, and each derivative costs a factor `q`.
  have gradient (i) : e.hodge.tangentVector (jacobian c.J c'.J ψ i) ∈ F 0 := by
    rw [mem_iff, ← map_rat_smul]
    exact e.hodge.tangentVector_apply_mem fun j ↦ by simpa [eq, ne] using hU i j
  have scaled : U⁻¹.1 = q • (jacobian c'.J c.J ψ⁻¹).map (toRingHom _ _ ψ) :=
    U.inv_eq_of_mul_eq_one_right (by rw [mul_smul_comm, ← smul_mul_assoc, ← eq, jacobian_mul_map])
  have step (i r w) (hw : w ∈ F r) :
      c.covariant (fun k ↦ ψ • jacobian c'.J c.J ψ⁻¹ k i) w ∈ F (r + 1) := by
    rw [mem_iff] at hw ⊢
    have power : q ^ ((r + 1 : ℕ) - 1 : ℤ) = q * q ^ (r - 1 : ℤ) := by simp [← zpow_one_add₀ ne]
    rw [power, ← covariant_smul]
    exact c.covariant_mem h.le stable (fun k ↦ (scaled ▸ hU' :) k i) hw
  -- The row `a` of `G` is a jet, whose order exceeds the degree of `a` by at most one.
  set order := (c'.β a).order
  have row : (c.gauge c' ψ).1 a ∈ F order := JetIndex.jet_mem F gradient step (c'.β a)
  obtain ⟨s, degree : order - 1 + s = e.hodge.degree e.hodge.μ a⟩ :=
    Int.le.dest (sub_le_iff_le_add'.2 (c'.isGradedByOrder.order_le a))
  have entry : (μₚ ^ k * c.gauge c' ψ).1 a b =
      (p ^ k : ℕ) ^ s * (q ^ (order - 1 : ℤ) • (c.gauge c' ψ).1 a) b := by
    rw [← map_pow, e.hodge.cocharacter_mul_apply, ← degree, add_comm]
    simp [q, zpow_add₀, NeZero.ne, Rat.smul_def, mul_assoc]
  exact Set.mem_of_eq_of_mem entry (S.mul_mem (pow_mem (natCast_mem S _) s) ((mem_iff ..).1 row b))

/-- The matrix `μ(p) ^ k G`, for the gauge matrix `G`. It has entries in `S` (`pow_mul_gauge_mem`).
It is invertible over `S`, since `G` carries one bracket with a perfect Killing form to another. -/
def divided : {V : GL (Fin m) S // V.map S.subtype = μₚ ^ k * c.gauge c' ψ} :=
  have carries : c.gauge c' ψ • (c.bundle.table.map h.source.x).map S.subtype =
      (c'.bundle.table.map (smulHom ψ h.smul_mem)).map S.subtype := by
    simpa [StructureConstants.map_map] using! c.gauge_smul_table c' ψ
  Classical.indefiniteDescription _ <| StructureConstants.exists_map_eq S.subtype_injective carries
    (c.bundle.isUnit_killing_map _) (by simpa using h.pow_mul_gauge_mem)
    (by simp [mul_pow, pow_right_comm _ k])

/-- The second point of the universal pair: the second chart maps to `S` by `ψ`, and the frame is
the inverse `V⁻¹ μ(p) ^ k` of the gauge matrix, where `V` is `h.divided`. -/
@[simps] def target : Framed m c'.ring S :=
  ⟨smulHom ψ h.smul_mem, h.divided.1⁻¹.rationalize * μₚ ^ k⟩

/-- In the function field the second point of the universal pair maps a function `f` of `c'` to
`ψ • f`, and its frame is the inverse of the gauge matrix. -/
theorem map_target :
    h.target.map S.subtype = ⟨(toRingHom _ _ ψ).comp c'.ring.subtype, (c.gauge c' ψ)⁻¹⟩ :=
  Framed.ext rfl (by simp [h.divided.2])

/-- The gauge matrix respects the connections. The charts `c` and `c'` map to `S` by the inclusion
(`source`) and by `ψ` (`target`), and the frame of `target`, the inverse gauge matrix, identifies
the two pulled back bundles with their flat frames (`IsHorizontal`). -/
theorem isHorizontal : c.bundle.IsHorizontal c'.bundle.toFlatChart h.source.x h.target := by
  -- Embed `S` in the meromorphic functions on a sheet, where `δ` are the partial derivatives of
  -- `c`. The Taylor coefficients along `δ` are those in the function field, so they lie in `S`.
  let j := (onSheet 1).comp S.subtype
  let δ := c.partialDeriv 1
  have integral (b α) : (Derivation.taylor δ (.id ℂ _) (j b)).coeff α ∈ j.range :=
    ⟨⟨_, h.coeff_taylor_mem _ b.2 α⟩,
      Derivation.map_coeff_taylor (onSheet 1) (c.onSheet_gradient 1) b.1 α⟩
  have injective : Function.Injective j := (onSheet 1).injective.comp S.subtype_injective
  -- The gauge matrix takes the flat frame `g` of the first chart to that of the second.
  let g := (c.frame 1)⁻¹
  have frames : g • h.target.map j = ⟨c'.toSheet (1 * ψ), (c'.frame (1 * ψ))⁻¹⟩ := by
    rw [← c.gauge_mul_frame c' ψ 1, ← Framed.map_map, map_target]
    exact Framed.ext (RingHom.ext fun _ ↦ onSheet_smul ..) (by simp [g])
  have flat (i) : c.bundle.IsFlat (δ i) (g • h.source.map j) := by
    simpa [g, Framed.map] using! c.isFlat_frame 1 _ i
  have flat' (i) : c'.bundle.IsFlat (δ i) (g • h.target.map j) :=
    frames ▸ c'.isFlat_frame (1 * ψ) _ i
  exact FlatChart.isHorizontal_of_isFlat injective (c.isCommuting_partialDeriv 1)
    (c.partialDeriv_coord 1) integral flat flat'

end HasGaugeIn

/-- Let `R` and `R'` contain the functions of `c` and of `c'`. Let the ring generated by `R` and
`ψ R'` contain the Taylor coefficients of its elements in the coordinates of `c`, and likewise its
translate by `ψ⁻¹` for `c'`. Then the Jacobian matrix of `ψ` is invertible over the ring
(`k = 0`). -/
theorem hasGaugeIn_sup {R R' : Subring T.FunctionField} (le : c.ring ≤ R) (le' : c'.ring ≤ R')
    (series : ∀ a ∈ R ⊔ ψ • R', ∀ α, (taylor c.J a).coeff α ∈ R ⊔ ψ • R')
    (series' : ∀ a ∈ R' ⊔ ψ⁻¹ • R, ∀ α, (taylor c'.J a).coeff α ∈ R' ⊔ ψ⁻¹ • R) :
    c.HasGaugeIn c' ψ (R ⊔ ψ • R') 0 :=
  -- Both rings are stable under derivatives. By the chain rule the inverse of the Jacobian matrix
  -- is the translate of the Jacobian matrix of `ψ⁻¹`.
  have stable (a ha) := gradient_mem (series a ha)
  have stable' (a ha) := gradient_mem (series' a ha)
  have chain : jacobian c.J c'.J ψ * (jacobian c'.J c.J ψ⁻¹).map (toRingHom _ _ ψ) = 1 :=
    jacobian_mul_map c.J c'.J
  have direct (i k) : jacobian c.J c'.J ψ i k ∈ R ⊔ ψ • R' :=
    stable _ (smul_mem_sup _ (le' (c'.coord i).2)) k
  have inverse (i k) : ψ • jacobian c'.J c.J ψ⁻¹ i k ∈ R ⊔ ψ • R' :=
    smul_mem_sup_of_mem_sup (stable' _ (smul_mem_sup _ (le (c.coord i).2)) k)
  { le := le.trans le_sup_left
    smul_mem _ ha := smul_mem_sup _ (le' ha)
    coeff_taylor_mem := series
    exists_jacobian_eq := ⟨⟨_, _, chain, mul_eq_one_comm.1 chain⟩, ⟨direct, inverse⟩, by simp⟩ }

variable (c c' ψ) in
/-- The entries of the gauge matrix are regular functions on the Hecke correspondence of `ψ` in
characteristic zero, the part of the tower over `c` that `ψ` carries over `c'`. -/
theorem hasGaugeIn_functions_sup : c.HasGaugeIn c' ψ (c.functions ⊔ ψ • c'.functions) 0 :=
  hasGaugeIn_sup c.ring_le_functions c'.ring_le_functions coeff_taylor_mem_functions_sup
    coeff_taylor_mem_functions_sup

omit [CharZero Ω] in
/-- A point `ξ` over `x` whose translate lies over `x'` is a point of the correspondence. -/
theorem exists_isAbove_functions_sup [Algebra A Ω] {x : _ →+* A} {x' : _ →+* A}
    (source : ξ.IsAbove x) (target : (ξ.translate ψ).IsAbove x') :
    ∃ ℓ : _ →+* Ω, ξ.IsAbove ℓ ∧
      ℓ.comp (hasGaugeIn_functions_sup c c' ψ).source.x = (algebraMap A Ω).comp x ∧
        ℓ.comp (hasGaugeIn_functions_sup c c' ψ).target.x = (algebraMap A Ω).comp x' :=
  have ⟨_, first⟩ := exists_isAbove_functions source
  have ⟨_, second⟩ := exists_isAbove_functions target
  have ⟨ℓ, values⟩ := exists_isAbove_sup (RingHom.id Ω).injective first second
  have gauge := hasGaugeIn_functions_sup c c' ψ
  ⟨ℓ, values, (values.mono gauge.le).unique source, (values.translate gauge.smul_mem).unique target⟩

omit [CharZero Ω] in
/-- **Hecke translates preserve good reduction.** If `ξ` lies over a point of a chart with values in
a valuation ring `O` with `|p| < 1`, then `ξ ψ` lies over such a point. -/
theorem exists_isAbove_translate_of_mem {O : ValuationSubring Ω} (lt : O.valuation p < 1)
    {x : c.ring →+* O} (source : ξ.IsAbove x) (ψ) :
    ∃ (c' : e.Chart) (z : c'.ring →+* O), (ξ.translate ψ).IsAbove z :=
  e.exists_isAbove ((c.isIntegralOver source lt).translate ψ)

omit [CharZero Ω] in
/-- A deck map `κ` fixes the coordinates, so they have the same values at `ξ` and at `ξ κ`. -/
theorem ratio_eq_of_mem_deckGroup {O : ValuationSubring Ω} {x x' : c.ring →+* O} {κ}
    (deck : κ ∈ T.deckGroup) (source : ξ.IsAbove x) (target : (ξ.translate κ).IsAbove x') (i) :
    x' (c.ratio i) = x (c.ratio i) := by
  let θ := c.ratio i
  have fixed : κ • θ.1 = θ := c.J.smul_chartRing deck _
  have value : (κ • θ.1, (x' θ).1) ∈ evaluationGraph ξ.toRingHom :=
    evaluationGraph.of_compSMul (target θ)
  rw [fixed] at value
  exact Subtype.ext (evaluationGraph.unique value (source θ))

/-! ### Graphs -/

section

variable {y : Framed m c.ring A} {y' : Framed m c'.ring A} {Γ : Subring (T.FunctionField × F)}

variable (c c' ψ y y' Γ) in
/-- The ring `Γ` of pairs of a modular function and an element of `F = A ⊗ ℚ` pairs each function of
the chart `c` with its value at `y`, each translate by `ψ` of a function of `c'` with its value at
`y'`, and the gauge matrix with the quotient of the frames. If `Γ` is the graph of a map, this map
is a point of the Hecke correspondence of `ψ` whose two images are `y` and `y'`. -/
@[mk_iff] structure IsHeckeGraph : Prop where
  /-- The functions of the first chart have their values at `y`. -/
  source_mem : ∀ a, (a.1, algebraMap A F (y.x a)) ∈ Γ
  /-- The translates by `ψ` of the functions of the second chart have their values at `y'`. -/
  target_mem : ∀ a, (ψ • a.1, algebraMap A F (y'.x a)) ∈ Γ
  /-- The value of the gauge matrix, by which `ψ` acts on the bundle, is the quotient of the
  frames. -/
  relates : ∀ i j, (c.gauge c' ψ i j, (y'.h⁻¹ * y.h) i j) ∈ Γ

/-- A larger ring of pairs holds the same values. -/
theorem IsHeckeGraph.mono (h : c.IsHeckeGraph c' ψ y y' Γ) {Γ'} (le : Γ ≤ Γ') :
    c.IsHeckeGraph c' ψ y y' Γ' :=
  ⟨fun a ↦ le (h.source_mem a), fun a ↦ le (h.target_mem a), fun i j ↦ le (h.relates i j)⟩

/-- Change of the ring of values along `π`: the pairs whose image lies in `Γ'` hold the values at
`y` and `y'` if and only if `Γ'` holds the values at their images. -/
theorem isHeckeGraph_comap (π : A →+* B) {Γ' : Subring (T.FunctionField × E)} :
    c.IsHeckeGraph c' ψ y y' (Γ'.comap (.prodMap (.id _) π.rationalize)) ↔
      c.IsHeckeGraph c' ψ (y.map π) (y'.map π) Γ' := by
  simp [isHeckeGraph_iff, ← map_inv, ← Matrix.map_mul, -coe_units_inv]

/-- A deck map has the gauge matrix `1`, so it keeps the frame. -/
theorem isHeckeGraph_of_mem_deckGroup (deck : ι ∈ T.deckGroup) {z}
    (source : ∀ a, (a.1, algebraMap A F (y.x a)) ∈ Γ)
    (target : ∀ a, (ι • a.1, algebraMap A F (z.x a)) ∈ Γ) (frame : z.h = y.h) :
    c.IsHeckeGraph c ι y z Γ :=
  ⟨source, target, fun i j ↦ by
    by_cases eq : i = j <;> simp [gauge_eq_one deck, frame, eq, Prod.mk_one_one, Prod.mk_zero_zero]⟩

/-- An element of inertia fixes the functions of the chart, so it links every point to itself. -/
theorem isHeckeGraph_of_mem_inertiaGroup (source : ∀ a, (a.1, algebraMap A F (y.x a)) ∈ Γ)
    (hι : ι ∈ T.inertiaGroup p) : c.IsHeckeGraph c ι y y Γ :=
  isHeckeGraph_of_mem_deckGroup hι.1 source
    (fun a ↦ ((AffineChart.mem_ring.1 a.2).2 ι hι).symm ▸ source a) rfl

end

/-! ### Links at a point -/

section

variable {y : Framed m c.ring Ω} {y' : Framed m c'.ring Ω} {y'' : Framed m c''.ring Ω}

variable (c c' ξ ψ y y') in
/-- The symmetry `ψ` *links* the framed point `y` to `y'` at the point `ξ` of the tower: `ξ` lies
over `y`, its translate `ξ ψ` lies over `y'`, and the isomorphism that `ψ` induces between the two
fibres of the bundle matches the frames. For example, inertia links every point to itself. -/
abbrev IsHeckeTranslateAt : Prop := c.IsHeckeGraph c' ψ y y' (evaluationGraph ξ.toRingHom)

/-- Let `ξ` lie over `y` and `ξ ψ` over `y'`. Then `ψ` links `y` to `y'` up to a change `g` of
the frame. -/
theorem exists_isHeckeTranslateAt (source : ξ.IsAbove y.x)
    (target : (ξ.translate ψ).IsAbove y'.x) :
    ∃ g : GL (Fin m) Ω, c.IsHeckeTranslateAt c' ψ ξ y (g • y') := by
  -- The gauge matrix `G` has a value `ℓ(G)` at `ξ`. Change the frame of `y'` to `y.h ℓ(G)⁻¹`.
  obtain ⟨ℓ, hℓ, -⟩ := exists_isAbove_functions_sup source target
  let G := (hasGaugeIn_functions_sup c c' ψ).divided
  have gauge : c.gauge c' ψ = G.1.map (Subring.subtype _) := by simp [G.2]
  let g := y.h * (G.1.map ℓ)⁻¹ * y'.h⁻¹
  have quotient : (g • y').h⁻¹ * y.h = G.1.map ℓ := by simp [g]
  exact ⟨g,
    { source_mem := source
      target_mem a := evaluationGraph.of_compSMul (target a)
      relates i j := by
        rw [gauge, quotient]
        exact hℓ (G.1 i j) }⟩

omit [CharZero Ω] in
/-- Let a point `ξ` and its translate `ξ ψ` lie over one point of a chart. If `ψ` is trivial away
from `p`, it lies in inertia. -/
theorem mem_inertiaGroup_of_away_eq_one [Algebra A Ω] {x : c.ring →+* A} (h : ξ.IsAbove x)
    (h' : (ξ.translate ψ).IsAbove x) (away : ψ.away p = 1) :
    ψ ∈ T.inertiaGroup p := by
  -- A symmetry is determined by its effect on one point and its components away from `p`.
  obtain ⟨ι, hι, multiple⟩ := c.exists_isMultiple h isClosed_inertiaGroup h'
  obtain rfl : ι = ψ := Point.eq_of_isMultiple multiple (hι.2.trans away.symm)
  exact hι

namespace IsHeckeTranslateAt

variable (link : c.IsHeckeTranslateAt c' ψ ξ y y')
include link

/-- The point `ξ` lies over `y`. -/
theorem source : ξ.IsAbove y.x := link.source_mem

/-- The translate `ξ ψ` lies over `y'`. -/
theorem target : (ξ.translate ψ).IsAbove y'.x :=
  fun a ↦ smul_mem_evaluationGraph_iff.1 (link.target_mem a)

/-- If `ψ` carries `y` to `y'` at `ξ` and `ψ'` carries `y'` to `y''` at `ξ ψ`, with their frames,
then `ψ ψ'` carries `y` to `y''` at `ξ`. -/
theorem trans (link' : c'.IsHeckeTranslateAt c'' ψ' (ξ.translate ψ) y' y'') :
    c.IsHeckeTranslateAt c'' (ψ * ψ') ξ y y'' where
  source_mem := link.source
  target_mem a := mul_smul ψ ψ' a.1 ▸ evaluationGraph.of_compSMul (link'.target_mem a)
  relates i j := by
    -- By the cocycle rule the gauge matrix of `ψ ψ'` is `ψ(G') G`; multiply the two values.
    rw [c.gauge_mul c', show y''.h⁻¹ * y.h = y''.h⁻¹ * y'.h * (y'.h⁻¹ * y.h) by group,
      Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, prod_mk_sum]
    exact sum_mem fun k _ ↦
      mul_mem (evaluationGraph.of_compSMul (link'.relates i k)) (link.relates k j)

omit link in
/-- **At a fixed point a rational automorphism acts on the fibre as on `𝔤`.** Let `δ` fix the point
`y` of the domain, and let its Hecke map carry the frame `w` of the fibre at `y` to the frame `w'`.
Then the maps from `𝔤` to the fibre in the two frames (`fibreMap`) differ by `δ`. -/
theorem fibreMap_eq {y : D.domain} {δ} {w w' : Framed m c.ring ℂ}
    (link : c.IsHeckeTranslateAt c (.hecke T δ) (.ofCone (y, 1)) w w') (fixes : δ.1 • y.1 = y) :
    c.fibreMap y w'.h = c.fibreMap y w.h * δ.1.1.map ((↑) : ℚ → ℂ) := by
  -- At `y` the jets `V` have the values `U`, and the gauge matrix `G` of `δ` has the value `M`.
  let V := c.jets 1
  let U := V.map (·.value y)
  let G := (c.gauge c (.hecke T δ)).1.map val
  let M := (w'.h⁻¹ * w.h).1
  have V_mem (i b) : V i b ∈ D.riemannDomain.regularAt y :=
    (JetChart.isCoordAt link.source).gradientJet_mem_regularAt ..
  have G_mem (i j) : Gᵀ i j ∈ D.riemannDomain.regularAt y :=
    (evaluationGraph.value_eq (link.relates j i)).1
  have G_value : Gᵀ.map (·.value y) = Mᵀ :=
    Matrix.ext fun i j ↦ (evaluationGraph.value_eq (link.relates j i)).2
  -- As `a = δ⁻¹` fixes `y`, the equation `a V Gᵀ = V ∘ a` gives `a U Mᵀ = U`.
  have hδ : D.IsRealAut (δ.1⁻¹.1.map (↑)) := δ⁻¹.2
  let a : Matrix (Fin n) (Fin n) ℂ := δ.1⁻¹.1.map (↑)
  have back : δ.1⁻¹.1.map (↑) *ᵥ y.1 = y.1 := by simpa only [fixes] using! inv_smul_smul δ.1 y.1
  have relation : a * (U * Mᵀ) = U :=
    calc _ = (a.map (algebraMap ℂ D.Meromorphic) * (V * Gᵀ)).map (·.value y) := by
          rw [Meromorphic.map_value_mul (by simp) (mul_apply_mem V_mem G_mem),
            Meromorphic.map_value_mul V_mem G_mem, Meromorphic.map_value_map_algebraMap, G_value]
      _ = (V.map (D.ratPull δ.1⁻¹.1)).map (·.value y) := by
          rw [← inv_mul_jets_mul_gauge, onSheet_one]
      _ = U := Matrix.ext fun _ _ ↦
          (Meromorphic.value_compAut hδ).trans (congrArg _ (Subtype.ext back))
  -- Transpose this, and use that `a` is an isometry for the Killing form `K`.
  let K := D.killing ℂ
  let d : Matrix (Fin n) (Fin n) ℂ := δ.1.1.map (↑)
  have isometry : aᵀ * K * a = K :=
    ((rationalGroup_le_autGroup δ⁻¹.2).map (Rat.castHom ℂ)).transpose_mul_killing_mul
      (δ.1⁻¹.map (Rat.castHom ℂ)).isUnit
  have adjoint : aᵀ * K = K * d := by
    simpa [a, d, Matrix.mul_assoc, ← map_mul_ratCast] using congr($isometry * d)
  calc w'.h.1 * (Uᵀ * K) = w'.h.1 * ((a * (U * Mᵀ))ᵀ * K) := by rw [relation]
    _ = w'.h.1 * M * (Uᵀ * K) * d := by simp [Matrix.mul_assoc, adjoint]
    _ = w.h.1 * (Uᵀ * K) * d := by rw [← Units.val_mul, mul_inv_cancel_left]

end IsHeckeTranslateAt

end

/-! ### Links with values in a ring -/

variable {y : Framed m c.ring A} {y' : Framed m c'.ring A} {y'' : Framed m c''.ring A}
    {f : GL (Fin m) F}

variable (c c' ψ y y') in
/-- The symmetry `ψ` *links* `y` to `y'`, so that `y'` is a Hecke translate of `y` with its frame:
both are images of one point of the Hecke correspondence of `ψ` (`IsHeckeGraph`). The model is a
quasi-isogeny of abelian varieties over `A` that matches bases of their de Rham cohomology. -/
def IsHeckeTranslate : Prop := ∃ Γ : Subring _, Γ.IsGraph ∧ c.IsHeckeGraph c' ψ y y' Γ

namespace IsHeckeTranslate

/-- Two points are linked if their images in an extension ring are. -/
theorem of_map {π : A →+* B} (injective : Function.Injective π)
    (link : c.IsHeckeTranslate c' ψ (y.map π) (y'.map π)) : c.IsHeckeTranslate c' ψ y y' :=
  have ⟨Γ, graph, h⟩ := link
  ⟨Γ.comap (.prodMap (.id _) π.rationalize),
    fun _ _ _ mem mem' ↦ π.rationalize_injective injective (graph mem mem'),
    (isHeckeGraph_comap π).2 h⟩

/-- Inertia links each point to itself. -/
theorem of_mem_inertiaGroup (hι : ι ∈ T.inertiaGroup p) : c.IsHeckeTranslate c ι y y :=
  ⟨(c.ring.subtype.prod ((algebraMap A F).comp y.x)).range,
    by simp +contextual [Subring.IsGraph],
    isHeckeGraph_of_mem_inertiaGroup (⟨·, rfl⟩) hι⟩

/-- Over a ring without additive torsion, the only Hecke translate of `y` by an element `ι` of
inertia, the Galois group of the tower over the charts, is `y` with its own basis. -/
theorem eq_of_mem_inertiaGroup [IsAddTorsionFree A] {z} (link : c.IsHeckeTranslate c ι y z)
    (hι : ι ∈ T.inertiaGroup p) : z = y := by
  -- The graph also links `y` to itself, and a function has only one value.
  obtain ⟨Γ, graph, h⟩ := link
  have h' : c.IsHeckeGraph c ι y y Γ := isHeckeGraph_of_mem_inertiaGroup h.source_mem hι
  have point (a) : z.x a = y.x a :=
    IsRationalization.injective A (graph (h.target_mem a) (h'.target_mem a))
  have frame : z.h⁻¹ * y.h = y.h⁻¹ * y.h :=
    Units.ext (Matrix.ext fun i j ↦ graph (h.relates i j) (h'.relates i j))
  exact Framed.ext (RingHom.ext point) (by simpa [inv_mul_eq_one] using frame)

variable (link : c.IsHeckeTranslate c' ψ y y')
include link

/-- A link remains one when both frames are multiplied by `g` on the left. -/
theorem smul (g : GL (Fin m) F) : c.IsHeckeTranslate c' ψ (g • y) (g • y') :=
  link.imp fun _ ⟨graph, h⟩ ↦ ⟨graph, { h with relates := by simpa [mul_assoc] using h.relates }⟩

/-- **Links preserve the Hodge filtration**: the quotient of the frames is a value of the gauge
matrix, which is triangular. -/
theorem flag_eq : y'.flag e.hodge = y.flag e.hodge := by
  obtain ⟨Γ, graph, h⟩ := link
  refine QuotientGroup.eq.2 fun i j lt ↦ ?_
  -- The entry is a value of the function zero, and so is zero.
  have zero : (c.gauge c' ψ).1 i j = 0 := c.gauge_mem_triangularMod c' ψ i j lt
  have value : (0, (y'.h⁻¹ * y.h).1 i j) ∈ Γ := zero ▸ h.relates i j
  exact graph value (zero_mem Γ)

/-- **Hecke translates preserve the bracket** that the frames carry over from the fibres: the
quotient of the frames is a value of the gauge matrix, which is an isomorphism of Lie algebras. -/
theorem bracket_eq : c'.bundle.bracket y' = c.bundle.bracket y := by
  obtain ⟨Γ, graph, h⟩ := link
  -- The graph is a ring with an embedding `i` in the function field, a map `ℓ` to the values, and
  -- maps `x`, `x'` from the two charts. Let `t`, `t'` be the structure constants there.
  let i := (RingHom.fst ..).comp Γ.subtype
  let ℓ := (RingHom.snd ..).comp Γ.subtype
  have injective : Function.Injective i := by
    -- Two pairs with one function have one value.
    rintro ⟨⟨f, b⟩, mem⟩ ⟨⟨_, b'⟩, mem'⟩ ⟨⟩
    simpa using graph mem mem'
  let ρ := (toRingHom _ _ ψ).comp c'.ring.subtype
  let x := (c.ring.subtype.prod ((algebraMap A F).comp y.x)).codRestrict Γ h.source_mem
  let x' := (ρ.prod ((algebraMap A F).comp y'.x)).codRestrict Γ h.target_mem
  let t := c.bundle.table.map x
  let t' := c'.bundle.table.map x'
  -- The gauge matrix is an isomorphism `V` from `t` to `t'` over this ring. Take its value.
  have lie : c.gauge c' ψ • t.map i = t'.map i := c.gauge_smul_table c' ψ
  obtain ⟨V, eq : V.map i = c.gauge c' ψ⟩ := StructureConstants.exists_map_eq injective lie
    (c.bundle.isUnit_killing_map _) fun a b ↦ ⟨⟨_, h.relates a b⟩, rfl⟩
  have carries : V • t = t' :=
    StructureConstants.map_injective injective (by simpa [StructureConstants.map_smul, eq])
  have quotient : V.map ℓ = y'.h⁻¹ * y.h :=
    GeneralLinearGroup.ext fun a b ↦ graph (V a b).2 (by simpa [← eq] using! h.relates a b)
  calc y'.h • t'.map ℓ = y'.h • V.map ℓ • t.map ℓ := by rw [← carries, StructureConstants.map_smul]
    _ = y.h • t.map ℓ := by rw [quotient, ← mul_smul, mul_inv_cancel_left]

/-- **Integral Hecke translates keep lattices and filtrations.** Let `A` have no additive torsion,
and let the quotient of the frames come from an invertible matrix `G` over `A`. If `f` gives the
lattice of `y` and its Hodge filtration modulo `J`, it gives those of `y'`. -/
theorem isStandardIn [IsAddTorsionFree A] (G : GL (Fin m) A) (eq : G.rationalize = y'.h⁻¹ * y.h) {J}
    (h : c.bundle.IsStandardIn y f J) : c'.bundle.IsStandardIn y' f J :=
  have upper : G.rationalize ∈ e.hodge.triangularMod e.hodge.μ (⊥ : Ideal F) :=
    eq ▸ QuotientGroup.eq.1 link.flag_eq
  have near : G ∈ e.hodge.triangularMod e.hodge.μ J := fun i j lt ↦
    (map_eq_zero_iff _ (IsRationalization.injective A)).1 (upper i j lt) ▸ J.zero_mem
  ⟨h.smul_table.trans link.bracket_eq.symm, Subgroup.inv_mul_mem_trans ⟨G, near, eq⟩ h.mem⟩

/-- Exactly standard frames of linked points differ by an automorphism of the split Lie algebra
`e.hodge` over `A ⊗ ℚ` that preserves the filtration. -/
theorem inv_mul_mem_filtered {f'} (h : c.bundle.IsStandardIn y f ⊥)
    (h' : c'.bundle.IsStandardIn y' f' ⊥) : f'⁻¹ * f ∈ e.hodge.parabolic F e.hodge.μ :=
  have flag : (f' : e.hodge.Flag F) = f := by rw [← h'.flag_eq, link.flag_eq, h.flag_eq]
  ⟨h.inv_mul_mem_autGroup_iff.2 (h'.smul_table.trans link.bracket_eq), QuotientGroup.eq.1 flag⟩

/-- The images of linked points in any ring are linked. -/
theorem map (π : A →+* B) : c.IsHeckeTranslate c' ψ (y.map π) (y'.map π) := by
  obtain ⟨Γ, graph, h⟩ := link
  -- Take the image of the graph. Two values of a function in it are images of equal values.
  refine ⟨Γ.map (.prodMap (.id _) π.rationalize), ?_,
    (isHeckeGraph_comap π).1 (h.mono fun _ mem ↦ ⟨_, mem, rfl⟩)⟩
  rintro _ _ _ ⟨⟨_, b⟩, mem, ⟨⟩⟩ ⟨⟨_, b'⟩, mem', ⟨⟩⟩
  exact congrArg π.rationalize (graph mem mem')

/-- **Hecke translates come from points of the tower.** Let `y'` be a Hecke translate of `y` by `ψ`.
Their images in an algebraically closed field of characteristic zero are evaluation at some point
`η` of the tower and at `η ψ`, and `ψ` takes one basis to the other (`IsHeckeTranslateAt`). For a
map from a ring of functions to such a field is evaluation at a point. -/
theorem specialise [IsAlgClosed Ω] (j : A →+* Ω) :
    ∃ η, c.IsHeckeTranslateAt c' ψ η (y.map j) (y'.map j) := by
  obtain ⟨Γ, graph, h⟩ := link.map j
  obtain ⟨η, source, common⟩ := c.exists_isAbove_isGraph (x := (y.map j).x) graph h.source_mem
  replace h := h.mono (le_sup_left (b := evaluationGraph η.toRingHom))
  have target : (η.translate ψ).IsAbove (y'.map j).x :=
    AffineChart.isAbove_translate_of_isGraph ψ common le_sup_right h.target_mem
  -- The frames match at `η` up to some `g`, so the gauge matrix has a value there. On the common
  -- extension it has only one value.
  obtain ⟨g, defined : c.IsHeckeTranslateAt c' ψ η (y.map j) (g • y'.map j)⟩ :=
    exists_isHeckeTranslateAt source target
  have same (i k) : ((y'.map j).h⁻¹ * (y.map j).h) i k = ((g • y'.map j).h⁻¹ * (y.map j).h) i k :=
    common (h.relates i k) ((defined.mono le_sup_right).relates i k)
  exact ⟨η, source, defined.target_mem, fun i k ↦ same i k ▸ defined.relates i k⟩

end IsHeckeTranslate

/-- A link at a point of the tower is a link, as the values at a point form a graph. -/
theorem IsHeckeTranslateAt.isHeckeTranslate {y y'} (link : c.IsHeckeTranslateAt c' ψ ξ y y') :
    c.IsHeckeTranslate c' ψ y y' :=
  ⟨_, fun _ _ _ ↦ evaluationGraph.unique, link⟩

namespace HasGaugeIn

variable {h : c.HasGaugeIn c' ψ S k}

variable (h y y') in
/-- The framed points `y`, `y'` are a *value* of the universal pair `h.source`, `h.target` over the
ring `S` of the correspondence: `y` extends to a point `ℓ` of `S`, and `y'` is the image of `ℓ` in
the second chart, with the basis of `y` carried over by the gauge matrix. -/
def IsValue : Prop := ∃ ℓ : S →+* A, ℓ.comp h.source.x = y.x ∧ y.h • h.target.map ℓ = y'

/-- Every value of the universal pair is a link. -/
theorem IsValue.isHeckeTranslate (value : h.IsValue y y') : c.IsHeckeTranslate c' ψ y y' := by
  obtain ⟨ℓ, below, rfl⟩ := value
  -- In the function field the identity map, whose graph is the diagonal, links the pair.
  have generic : c.IsHeckeTranslate c' ψ (h.source.map S.subtype) (h.target.map S.subtype) := by
    rw [h.map_target]
    exact ⟨(RingHom.snd ..).eqLocus (.fst ..), fun _ _ _ eq eq' ↦ eq.trans eq'.symm,
      { source_mem := by simp, target_mem := by simp, relates _ := by simp }⟩
  -- Descend to `S`, take the value under `ℓ` and change both frames by that of `y`.
  have framed : c.IsHeckeTranslate c' ψ (y.h • h.source.map ℓ) (y.h • h.target.map ℓ) :=
    ((generic.of_map S.subtype_injective).map ℓ).smul y.h
  rwa [h.smul_map_source below] at framed

/-- The image of a value in any ring is a value. -/
theorem IsValue.map (value : h.IsValue y y') (π : A →+* B) : h.IsValue (y.map π) (y'.map π) := by
  obtain ⟨ℓ, below, rfl⟩ := value
  exact ⟨π.comp ℓ, congr(π.comp $below), by simp⟩

/-- A value remains one when both frames are multiplied by `g` on the left. -/
theorem IsValue.smul (value : h.IsValue y y') (g : GL (Fin m) F) : h.IsValue (g • y) (g • y') := by
  obtain ⟨ℓ, below, rfl⟩ := value
  exact ⟨ℓ, below, mul_smul ..⟩

/-- Let `A` have no additive torsion and be complete for an ideal `J` with convergent divided
powers. The gauge matrix is horizontal, so a value follows each transport of its first point
modulo `J`. -/
theorem IsValue.exists_isParallelTransport [IsAddTorsionFree A] {J : Ideal A} [IsAdicComplete J A]
    [ConvergentDividedPowers p J] (value : h.IsValue y y') {z}
    (moved : c.bundle.IsParallelTransport y z J) :
    ∃ z', h.IsValue z z' ∧ c'.bundle.IsParallelTransport y' z' J := by
  obtain ⟨ℓ, below, rfl⟩ := value
  obtain ⟨ℓ', below', parallel⟩ := h.isHorizontal.exists_isParallelTransport moved below
  exact ⟨_, ⟨ℓ', below', rfl⟩, parallel⟩

end HasGaugeIn

/-- **Points of the correspondence lift** along a surjection `π` with complete source. Let `ℓ₀` be a
point of the correspondence over the image of `y`. Then `y` is the first point of a value of the
universal pair whose second point lifts that of `ℓ₀`. -/
theorem exists_isValue {π : A →+* B} (surjective : Function.Surjective π)
    [IsAdicComplete (RingHom.ker π) A] {ℓ₀}
    (below : RingHom.comp ℓ₀ (hasGaugeIn_functions_sup c c' ψ).source.x = π.comp y.x) :
    ∃ z, (hasGaugeIn_functions_sup c c' ψ).IsValue y z ∧
      π.comp z.x = ℓ₀.comp (hasGaugeIn_functions_sup c c' ψ).target.x :=
  have etale : (Subring.inclusion (hasGaugeIn_functions_sup c c' ψ).le).FormallyEtale :=
    c.formallyEtale_of_le e.isEtaleTower (c.formallyEtale_functions_sup ψ _)
  have ⟨ℓ, above, lifts⟩ :=
    etale.formallySmooth.exists_lift_of_isAdicComplete surjective y.x ℓ₀ below
  ⟨_, ⟨ℓ, above, rfl⟩, lifts ▸ rfl⟩

namespace IsHeckeTranslate

variable (link : c.IsHeckeTranslate c' ψ y y')
include link

/-- Let `ξ` be any point over the image of `y` in an algebraically closed field. Then `ι ψ` links
the images of `y` and `y'` at `ξ`, for some `ι` in inertia. -/
theorem exists_isHeckeTranslateAt [IsAlgClosed Ω] (j : A →+* Ω)
    (hξ : ξ.IsAbove (j.comp y.x)) :
    ∃ ι ∈ T.inertiaGroup p, c.IsHeckeTranslateAt c' (ι * ψ) ξ (y.map j) (y'.map j) := by
  obtain ⟨η, linkAt⟩ := link.specialise j
  obtain ⟨ι, hι, multiple⟩ := c.exists_isMultiple hξ isClosed_inertiaGroup linkAt.source
  have first : c.IsHeckeTranslateAt c ι ξ (y.map j) (y.map j) :=
    isHeckeGraph_of_mem_inertiaGroup hξ hι
  -- Values do not change under scaling in the cone.
  exact ⟨ι, hι, first.trans
    (linkAt.mono fun _ ↦ (evaluationGraph.of_isScalarMultiple · multiple.symm))⟩

omit link in
/-- **A symmetry that carries a point of the domain to itself is rational away from `p`.** Let `z`
be a point of the chart with a basis of the fibre, whose complex image is evaluation at the point
`y` of the domain. Let the Hecke translate of `z` by `χ` be the same point with the basis multiplied
by `b`. Then some rational automorphism `δ` fixes `y`, equals `χ` away from `p` and is integral at
`p` if `χ` is, and the projection of `𝔤` onto the fibre at `y` (`fibreMap`) turns `δ` into `b`. -/
theorem exists_hecke {y : D.domain} {z : Framed m c.ring A} {χ} {b : GL (Fin m) F}
    (link : c.IsHeckeTranslate c χ z (b • z)) (j : A →+* ℂ)
    (values : (Point.ofCone (y, 1)).IsAbove (j.comp z.x)) :
    ∃ δ, (Symmetry.hecke T δ).away p = χ.away p ∧
      (χ ∈ T.integralGroup p → .hecke T δ ∈ T.integralGroup p) ∧ δ.1 • y.1 = y ∧
      (b.map j.rationalize).1 * c.fibreMap y (z.map j).h =
        c.fibreMap y (z.map j).h * δ.1.1.map ((↑) : ℚ → ℂ) := by
  -- Up to inertia `ι` the link holds at `y`. The points `y ι χ` and `y` lie over the image of `z`,
  -- so they differ by inertia `ι'`, and `ι χ ι'` is some `δ`.
  obtain ⟨ι, hι, linkAt⟩ := link.exists_isHeckeTranslateAt j values
  obtain ⟨ι', hι', loop⟩ := AffineChart.exists_isMultiple linkAt.target isClosed_inertiaGroup values
  rw [← Point.translate_mul] at loop
  obtain ⟨δ, eq : ι * χ * ι' = .hecke T δ, fixes : δ.1 • y.1 = y⟩ :=
    (ι * χ * ι').exists_eq_adelicHecke_toAdelicClosure loop
  have integral (hχ : χ ∈ T.integralGroup p) : .hecke T δ ∈ T.integralGroup p := eq ▸
    mul_mem (mul_mem (deckGroup_le_integralGroup hι.1) hχ) (deckGroup_le_integralGroup hι'.1)
  have hecke : c.IsHeckeTranslateAt c (.hecke T δ) (.ofCone (y, 1)) (z.map j) ((b • z).map j) :=
    eq ▸ linkAt.trans (isHeckeGraph_of_mem_inertiaGroup linkAt.target hι')
  exact ⟨δ, by simp [← eq, hι.2, hι'.2], integral, fixes,
    by simpa [JetChart.fibreMap, Matrix.mul_assoc] using hecke.fibreMap_eq fixes⟩

section

variable [IsDomain A] [CharZero A]

local notation "𝒿" => algebraMap A (AlgebraicClosure (FractionRing A))

/-- Over a domain of characteristic zero, if `ψ` links `y` to `y'`, then `ψ⁻¹` links `y'` to `y`. -/
theorem symm : c'.IsHeckeTranslate c ψ⁻¹ y' y := by
  -- Over an algebraic closure there is a link back to some frame at `y`, and the round trip is a
  -- link by `1`.
  obtain ⟨ξ, forth⟩ := link.specialise 𝒿
  obtain ⟨g, back⟩ := Chart.exists_isHeckeTranslateAt (ψ := ψ⁻¹) (y' := y.map 𝒿) forth.target
    (by simpa only [← Point.translate_mul, mul_inv_cancel, ξ.translate_one] using forth.source)
  rw [(forth.trans back).isHeckeTranslate.eq_of_mem_inertiaGroup (by simp)] at back
  exact back.isHeckeTranslate.of_map (FaithfulSMul.algebraMap_injective ..)

/-- Over a domain of characteristic zero, if `ψ` links `y` to `y'` and `ψ'` links `y'` to `y''`,
then `ψ ι ψ'` links `y` to `y''` for some `ι` in inertia. -/
theorem exists_trans (link' : c'.IsHeckeTranslate c'' ψ' y' y'') :
    ∃ ι ∈ T.inertiaGroup p, c.IsHeckeTranslate c'' (ψ * ι * ψ') y y'' := by
  -- Over an algebraic closure, realise the second link at the end of the first.
  obtain ⟨ξ, first⟩ := link.specialise 𝒿
  obtain ⟨ι, hι, second⟩ := link'.exists_isHeckeTranslateAt 𝒿 first.target
  exact ⟨ι, hι, mul_assoc ψ ι ψ' ▸ (first.trans second).isHeckeTranslate.of_map
    (FaithfulSMul.algebraMap_injective ..)⟩

/-- **Hecke correspondences are unramified in characteristic zero.** Let `y'` and `z` be Hecke
translates of `y`, over a domain of characteristic zero, by symmetries with the same components away
from `p`. If they have the same point under one map `j` to an algebraically closed field of
characteristic zero, they are equal, with their frames. -/
theorem eq_of_comp_eq [IsAlgClosed Ω] {z} (link' : c.IsHeckeTranslate c' ψ' y z) {j : A →+* Ω}
    (same : j.comp y'.x = j.comp z.x) (away : ψ.away p = ψ'.away p := by rfl) : y' = z := by
  -- Some `χ = ψ⁻¹ ι ψ'` links `y'` to `z`. It keeps their common value, so it lies in inertia.
  obtain ⟨ι, hι, across⟩ := link.symm.exists_trans link'
  set χ := ψ⁻¹ * ι * ψ'
  obtain ⟨ξ, value⟩ := across.specialise j
  have source : ξ.IsAbove (j.comp z.x) := same ▸ value.source
  have inertial : χ ∈ T.inertiaGroup p :=
    mem_inertiaGroup_of_away_eq_one source value.target (by simp [χ, hι.2, away])
  exact (across.eq_of_mem_inertiaGroup inertial).symm

end

omit link in
/-- **Hecke correspondences commute with parallel transport.** Let the domain `F` over `ℚ` be
complete for the kernel of a map `π` onto an algebraically closed field. If `z` is a Hecke translate
of `y`, then each transport of `y` modulo this kernel has a transport of `z` as a Hecke
translate. -/
theorem exists_isParallelTransport [IsDomain F] [IsAlgClosed Ω] {π : F →+* Ω}
    [IsAdicComplete (RingHom.ker π) F] (surjective : Function.Surjective π) {y y₁ z}
    (link : c.IsHeckeTranslate c' ψ y z)
    (moved : c.bundle.IsParallelTransport y y₁ (RingHom.ker π)) :
    ∃ z₁, c.IsHeckeTranslate c' ψ y₁ z₁ ∧ c'.bundle.IsParallelTransport z z₁ (RingHom.ker π) := by
  -- The link is a value of the universal pair, as the correspondence is étale over the chart.
  have := algebraRat.charZero F
  obtain ⟨ξ, linkAt⟩ := link.specialise π
  obtain ⟨ℓ₀, -, source, target⟩ := exists_isAbove_functions_sup linkAt.source linkAt.target
  obtain ⟨z', value, lifts⟩ := exists_isValue surjective source
  obtain rfl : z = z' := link.eq_of_comp_eq value.isHeckeTranslate (lifts.trans target).symm
  -- The gauge matrix is horizontal, so the value follows the transport.
  obtain ⟨z₁, value₁, parallel⟩ := value.exists_isParallelTransport moved
  exact ⟨z₁, value₁.isHeckeTranslate, parallel⟩

end IsHeckeTranslate

end HermitianDatum.CongruenceTower.DeRhamPrime.Chart



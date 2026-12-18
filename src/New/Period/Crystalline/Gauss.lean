import New.Period.Crystalline.Correspondence
import New.Period.Crystalline.Igusa

/-!
# The tower at `p` is crystalline at Gauss points

This file proves the crystalline comparison for the `p`-power levels of a Shimura variety, a known
result, at points whose reduction modulo `p` is generic (*Gauss points*). `T` is the tower of all
congruence covers, `p` a large split prime of good reduction (`DeRhamPrime`), `μ` the Hodge
cocharacter, `G` the automorphisms of the Lie algebra that preserve its conjugacy class, `M` the
centraliser of `μ`, `s = μ(p)⁻¹`, and `o = G(ℤ_p)` the base vertex; the coset `g o` stands for a
lattice. An *isogeny* `ψ` (`isogenyGroup`) is a Hecke correspondence that is integral at `p` on
the compact factors. It moves a point `η` of `T` to `η ψ`, and on the other factors it has a
component `ψ_p ∈ G(ℚ_p)`. A *period point* is a lift to `A_inf` of the image of `η` in the variety,
with a basis `X` of its `ℤ_p`-lattice of Fontaine and Laffaille.

Main result (`exists_isCrystalline_of_isGenericIdeal`): a Gauss point `η` has a period point such
that the lattice at `η ψ` has the basis `X ψ_p` for every isogeny `ψ`. It suffices to treat the
generic point over the completed algebraic closure `C` of the function field. Pair `ψ_p` with the
matrix of `ψ` between *Igusa lifts* (`IsIgusa`: period points on which Frobenius is a symmetry of
type `μ(p)`). The closure of these pairs (`latticePairs`) is the graph of a map of vertices.
Isogenies that fix the place act on it through endomorphisms of `C`. Its stabiliser holds a pair
from Frobenius, with both entries in `μ(p) M(ℤ_p)`, and integral pairs from inertia; from these
one gets pairs of unipotent elements in it (`exists_forall_translation_mem`). By
`Crystalline.Correspondence` the map is `g o ↦ a g o` for one `a`, and `X a` is the basis sought.
Read by `Crystalline.Main`; the glossary is in `Crystalline.Slope`.

Reference: Esnault, Groechenig, appendix to Pila, Shankar, Tsimerman, Canonical heights on Shimura
varieties and the André–Oort conjecture, 2021, Thm A.22; ibid. Cor 5.3, Thm 5.1.
-/

open Matrix MinusculeChevalleyLattice ChevalleyLattice CompleteField MulSemiringAction Pointwise

noncomputable section

namespace HermitianDatum.CongruenceTower.DeRhamPrime

variable {n m : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} [T.GoodReduction v] {e : T.DeRhamPrime v m}
  {c c₀ : e.Chart} {C L : CompleteField p} {ξ : T.Point C} {β κ ψ : T.Symmetry}
  {O : ValuationSubring T.FunctionField}

local notation "s" => stepDown e.hodge p
local notation "𝒢" => padicIntegralGroup p e.hodge
local notation "𝐌" => levi e.hodge.toChevalleyLattice ℚ_[p] e.hodge.μ
local notation "𝐊" => Subring.generalLinear (Fin m) (PadicInt.subring p)
local notation "𝔮" => GeneralLinearGroup.map (DeRhamPlus.ofPadic p _)
local notation "ϱ" => hodgeComponent e

variable (standard : e.localComponent β * e.stepDown p ∈ e.padicIntegralLevi p)

include standard in
/-- **Inertia moves one neighbour of the base vertex to all its integral translates.** Let `O` be a
Gauss place, a valuation ring of the function field centred at the generic point modulo `p`. Let `β`
be a Frobenius element of `O` (`IsCanonicalLift`) whose component at `p` lies in `μ(p) M(ℤ_p)`, so
that `β⁻¹ o = s o` for `s = μ(p)⁻¹`. For each tangent vector `y ∈ 𝔤₋₁ ⊗ ℤ_p`, some `κ` in the
inertia group of `O` has `s⁻¹ exp(y)⁻¹ κ_p s ∈ G(ℤ_p)`, that is, `κ_p s o = exp(y) s o`. Here
`exp(y) = exp(ad y)` is the translation by `y`. -/
theorem exists_mem_placeInertia_conj_mem (lift : e.IsCanonicalLift O β)
    (y : Fin D.dim → ℤ_[p]) : ∃ κ ∈ T.placeInertia O,
      s⁻¹ * ((e.hodge.translation (algebraMap _ _ ∘ y))⁻¹ * ϱ κ) * s ∈ 𝒢 := by
  -- Extend `exp y` to `g` by the identity. Each `sʲ g s⁻ʲ` extends `exp(pʲ y)`, so it is integral.
  obtain ⟨g, eq : e.restrict g = e.hodge.translation (algebraMap _ _ ∘ y), fixes⟩ :=
    e.isHodgeProjection_padic.exists_restrict_eq e.compactPart_hodge
      translation_mem_classStabilizer
  let s₀ : e.conjClassStabilizer _ := ⟨e.stepDown p, cocharacter_mem_classStabilizer⟩
  have step : e.restrict s₀ = s := restrict_stepDown
  have integral (j : ℕ) : (s₀ ^ j * g * (s₀ ^ j)⁻¹).1 ∈ e.padicIntegralGroup p := by
    have scaled : e.restrict (s₀ ^ j * g * (s₀ ^ j)⁻¹) =
        e.hodge.translation (algebraMap _ _ ∘ ((p : ℤ_[p]) ^ j • y)) := by
      simpa [step, eq, Function.comp_def, Pi.smul_def] using stepDown_conj_translation j _
    refine mem_padicIntegralGroup_of_restrict
      (Subgroup.mem_sup_right (conj_mem_fixingCompact _ (s₀ ^ j).2 _ fixes))
      (e.hodge.padicIntegralGroup_le_generalLinear ?_)
    exact scaled ▸ (translation_mem_iff e.isLargeCharacteristic_hodge).2 ⟨_, rfl⟩
  -- Let `o` be the base vertex. Then `g o = o`, and `g s⁻¹ o = β o` as `s g⁻¹ β = (s g s⁻¹)⁻¹ s β`
  -- is integral. So `g s o` lies in the big cell opposite to `β o`, the inertia orbit of `β⁻¹ o`.
  have parent : ↑(g * s₀.1⁻¹) = β • e.baseVertex := QuotientGroup.eq.2 <| by
    simpa [s₀, mul_assoc] using mul_mem (inv_mem (integral 1)) (stepDown_mul_mem standard)
  have cell : ↑(g * s₀.1) ∈ e.bigCell e.baseVertex (β • e.baseVertex) :=
    ⟨g, QuotientGroup.eq.2 (by simpa using integral 0), parent, rfl⟩
  obtain ⟨⟨κ, hκ⟩, moves : κ • β⁻¹ • e.baseVertex = ↑(g * s₀.1)⟩ :=
    (lift.orbit_eq_bigCell (lift.child (Classical.arbitrary _))).ge cell
  -- As `β⁻¹ o = s o`, this says `κ s o = g s o`. Restrict to the noncompact factors.
  let k : e.conjClassStabilizer _ := ⟨_, e.localComponent_mem_conjClassStabilizer κ⟩
  have same : (s₀⁻¹ * (g⁻¹ * k) * s₀).1 ∈ e.padicIntegralGroup p := by
    simpa [mul_assoc] using mul_mem (QuotientGroup.eq.1 moves.symm) standard.1
  exact ⟨κ, hκ, by simpa [step, eq] using! restrict_mem_padicIntegralGroup same⟩

namespace Chart.PeriodPoint

variable {P : c.PeriodPoint C.ring}

variable (P ξ) in
/-- The *lattice pairs* of the period point `P` at `ξ`: the closure of the set of pairs `(ψ_p, h)`
of matrices over `ℚ_p`, where `ψ` is an isogeny, the translate `ξ ψ` has an Igusa lift `P'`
(`IsIgusa`), and `h` is the matrix of `ψ` in the bases of `P` and `P'` (`IsHeckeMatrix`). For the
standard lattice `Λ`, the lattice `ψ_p Λ` is given by the level structure, and `h Λ` is the lattice
of Fontaine and Laffaille at `ξ ψ`, written in the basis of `P`. So the set is the graph of a map
from the first kind of lattices to the second. For an abelian scheme both describe the Tate module
of an isogenous one. -/
def latticePairs : Set (GL (Fin m) ℚ_[p] × GL (Fin m) ℚ_[p]) :=
  closure {x | ∃ ψ ∈ e.isogenyGroup, ϱ ψ = x.1 ∧
    ∃ (β : _) (c' : e.Chart) (P' : c'.PeriodPoint C.ring), P'.IsIgusa (ξ.translate ψ) β ∧
      P.IsHeckeMatrix ψ P' (𝔮 x.2)}

/-- **The lattice pairs form the graph of a map, with a partial injectivity.** Let `x = (x₁, x₂)`
and `w = (w₁, w₂)` be lattice pairs, `Λ` the standard lattice, `o = G(ℤ_p)` and `s = μ(p)⁻¹`. If
`x₁ Λ = w₁ Λ`, then `x₂ o = w₂ o`. If `x₁ s⁻¹ Λ = w₁ s⁻¹ Λ` and `x₂ Λ = w₂ Λ`, then `x₁ o = w₁ o`.
These two clauses are `IsCompatiblePair` for `x⁻¹ w`. -/
theorem isCompatiblePair :
    ∀ x ∈ P.latticePairs ξ, ∀ w ∈ P.latticePairs ξ, e.hodge.IsCompatiblePair (x⁻¹ * w) := by
  -- The condition is closed, so let `x` and `w` lie on the graph.
  refine fun x hx w hw ↦ (isClosed_isCompatiblePair e.isLargeCharacteristic_hodge).closure_subset
    (map_mem_closure₂ (f := fun x w ↦ x⁻¹ * w) (by fun_prop) hx hw ?_)
  -- The quotient `κ` of the two symmetries has the component `x₁⁻¹ w₁` and the matrix `x₂⁻¹ w₂`.
  rintro x ⟨ψ, hψ, hx, β, _, P₁, first, link⟩ w ⟨χ, hχ, hw, β', _, P₂, second, link'⟩
  obtain ⟨κ, rfl⟩ := mul_left_surjective ψ χ
  have component : (x⁻¹ * w).1 = ϱ κ := by simp [← hx, ← hw]
  have hκ : κ ∈ e.isogenyGroup := (mul_mem_cancel_left hψ).1 hχ
  change e.hodge.IsCompatiblePair (x⁻¹ * w)
  rw [IsCompatiblePair, component]
  refine ⟨fun near ↦ ?_, fun near mem ↦ ?_⟩
  · -- If `κ` is integral, so is its matrix.
    exact inv_mul_mem_of_mem_heckeMatrices ⟨_, P₁, first.isAbove, link⟩
      ⟨_, P₂, second.isAbove, link'⟩ (by simpa using mem_integralGroup_of_hodgeComponent hκ near)
  -- If `κ` fixes `β Λ = β' Λ = s⁻¹ Λ`, then `β⁻¹ κ β'` is integral. So is `κ`, if its matrix is.
  have keeps : (s * ϱ β)⁻¹ * (s * ϱ κ * s⁻¹) * (s * ϱ β') ∈ 𝐊 := mul_mem
    (mul_mem (inv_mem (padicIntegralGroup_le_generalLinear (stepDown_mul_mem first.step))) near)
    (padicIntegralGroup_le_generalLinear (stepDown_mul_mem second.step))
  have parent : β⁻¹ * κ * β' ∈ T.integralGroup p := mem_integralGroup_of_hodgeComponent
    (mul_mem (mul_mem (inv_mem first.mem_isogenyGroup) hκ) second.mem_isogenyGroup)
    (by simpa [mul_assoc] using keeps)
  rw [Point.translate_mul] at second
  have across : P₁.IsHeckeMatrix κ P₂ (𝔮 (x⁻¹ * w).2) := by
    simpa using link.inv_mul first.isAbove link' second.isAbove
  exact hodgeComponent_mem_padicIntegralGroup (first.mem_integralGroup second mem across parent)

/-- Passing to the closure adds no lattices. Let `P` be a period point that lifts the image of `ξ`
in the chart, with the basis `X`, let `ψ` be an isogeny, and let `x` be a lattice pair with
`x₁ o = ψ_p o` and `x₂ o = g o`, where `o = G(ℤ_p)`. Then `X g` is a basis of the lattice of
Fontaine and Laffaille at `ξ ψ` (`heckeMatrices`). -/
theorem mem_heckeMatrices_of_mem_latticePairs (under : ξ.IsAbove P.value)
    (hψ : ψ ∈ e.isogenyGroup) {x g} (hx : x ∈ P.latticePairs ξ)
    (near : x⁻¹ * (ϱ ψ, g) ∈ (𝒢).prod 𝒢) : 𝔮 g ∈ P.heckeMatrices ξ ψ := by
  -- A point `w` of the graph near `x` gives the same two lattices.
  obtain ⟨w, close : w.1⁻¹ * x.1 ∈ 𝐊, hw⟩ := _root_.mem_closure_iff.1 hx
    {w | w.1⁻¹ * x.1 ∈ 𝐊} (PadicInt.isOpen_generalLinear.preimage (by fun_prop))
    (by simp [one_mem])
  have first : w.1⁻¹ * ϱ ψ ∈ 𝐊 := by
    simpa [mul_assoc] using mul_mem close (padicIntegralGroup_le_generalLinear near.1)
  have second : w.2⁻¹ * g ∈ 𝒢 := by
    simpa [mul_assoc] using mul_mem ((isCompatiblePair w (subset_closure hw) x hx).1 close) near.2
  -- Each matrix `γ` of `ψ` is `w₂ k` with `k` integral.
  obtain ⟨χ, hχ, component, _, c', P', lift, link⟩ := hw
  have integral : χ⁻¹ * ψ ∈ T.integralGroup p :=
    mem_integralGroup_of_hodgeComponent (mul_mem (inv_mem hχ) hψ) (by simpa [component] using first)
  obtain ⟨γ, mem⟩ := exists_mem_heckeMatrices under ψ
  obtain ⟨k, hk, eq : _ = 𝔮 w.2 * 𝔮 k⟩ := exists_eq_mul ⟨c', P', lift.isAbove, link⟩ mem integral
  simpa [eq, PeriodPoint.mul, mul_assoc] using
    mul_mem_heckeMatrices mem 1 ⟨k⁻¹ * (w.2⁻¹ * g), mul_mem (inv_mem hk) second⟩

/-- Let `P` be an Igusa lift of `ξ`, and let left multiplication by a pair `γ = (γ₁, γ₂)` of
matrices send the lattice pairs to lattice pairs. If `γ₁` lies in `G(ℤ_p)`, so does `γ₂`. -/
theorem IsIgusa.mem_prod_of_mapsTo (igusa : P.IsIgusa ξ β) {γ}
    (maps : Set.MapsTo (γ * ·) (P.latticePairs ξ) (P.latticePairs ξ)) (first : γ.1 ∈ 𝒢) :
    γ ∈ (𝒢).prod 𝒢 := by
  -- The identity has the matrix `1`: it fixes `P`, and no change of basis is needed.
  have link : P.IsHeckeMatrix 1 P (𝔮 1) := by
    refine ⟨1, P.toDeRhamPlus, .of_mem_inertiaGroup (one_mem _), ?_, by simp⟩
    simpa using! FlatChart.IsParallelTransport.refl
  -- So `(1, 1)` and its image `γ` are lattice pairs.
  have one : (1, 1) ∈ P.latticePairs ξ :=
    subset_closure ⟨1, one_mem _, map_one _, β, c, P, by simpa using igusa, link⟩
  have image : γ * 1 ∈ P.latticePairs ξ := maps one
  -- `γ₁` fixes the standard lattice, so `γ₂` fixes the base vertex.
  have second : γ.1 ∈ 𝐊 → γ.2 ∈ 𝒢 := by simpa using (isCompatiblePair 1 one _ image).1
  exact ⟨first, second (padicIntegralGroup_le_generalLinear first)⟩

/-! ### The generic point at a Gauss place -/

section

variable {ρ : T.FunctionField →+* C}
  (initial : ∀ {ℓ}, C.ring.comap ℓ = C.ring.comap ρ → ∃ f : C.ring →+* C.ring,
    f.rationalize.comp ρ = ℓ)
  (igusa : P.IsIgusa (c₀.J.ξ.map ρ) β) (lift : e.IsCanonicalLift (C.ring.comap ρ) β)
include initial igusa

local notation "ξ₀" => Point.map c₀.J.ξ ρ
local notation "𝒮" => latticePairs ξ₀ P
local notation "Γ" => MulAction.stabilizer (GL (Fin m) ℚ_[p] × GL (Fin m) ℚ_[p]) 𝒮

/-- **The decomposition group acts on the lattice pairs.** Let `ξ₀` be the image of the generic
point under an embedding `ρ` of the function field in `C`, and `P` an Igusa lift of `ξ₀` for `β`.
Suppose that each embedding in `C` that induces the same place is `ρ` followed by an endomorphism of
`C` that keeps its valuation ring, as when `C` is the completed algebraic closure. Let `κ` be an
isogeny that is integral away from `p` and fixes the place. Then `ξ₀ κ` has an Igusa lift `P'` for
`β`, and for each matrix `h` over `ℚ_p` of `κ` from `P` to `P'`, left multiplication by `(κ_p, h)`
sends the set `𝒮` of lattice pairs of `P` into itself. -/
theorem exists_mapsTo_latticePairs (hκ : κ ∈ e.isogenyGroup)
    (keeps : κ ∈ T.isometryGroup p (C.ring.comap ρ)) :
    ∃ P' : c.PeriodPoint C.ring, P'.IsIgusa ((ξ₀).translate κ) β ∧
      ∀ {h}, P.IsHeckeMatrix κ P' (𝔮 h) → Set.MapsTo ((ϱ κ, h) * ·) 𝒮 𝒮 := by
  -- An endomorphism `f` takes `ξ₀` to a multiple of `ξ₀ κ`. Apply it to all Igusa lifts.
  obtain ⟨f, eq⟩ := initial (ℓ := ρ.comp (toRingHom _ _ κ)) <|
    SetLike.ext (MulAction.mem_stabilizer_set.1 keeps.2)
  have marking : ((ξ₀).translate κ).IsMultiple (c₀.J.ξ.map (f.rationalize.comp ρ)) :=
    eq ▸ .map (c₀.J.isMarking_ξ κ) ρ
  refine ⟨P.map f, igusa.map f marking, fun {h} link ↦ .closure ?_ (continuous_const_mul _)⟩
  rintro x ⟨ψ, hψ, component, β', c', P', igusa', link'⟩
  have moved : (P'.map f).IsIgusa ((ξ₀).translate (κ * ψ)) β' :=
    igusa'.map f (by simpa only [Point.translate_mul] using! marking.translate ψ)
  have composite : P.IsHeckeMatrix (κ * ψ) (P'.map f) (𝔮 (h * x.2)) := by
    simpa using link.trans igusa.isAbove (link'.map f) moved.isAbove
  exact ⟨κ * ψ, mul_mem hκ hψ, by simp [component], β', c', _, moved, composite⟩

include lift

/-- Let `ρ`, `ξ₀` and its Igusa lift `P` for `β` be as in `exists_mapsTo_latticePairs`, and let `β`
be a Frobenius element (`IsCanonicalLift`) of the Gauss place that `ρ` induces. Let `Γ` be the group
of the pairs of matrices whose left multiplication preserves the set `latticePairs ξ₀ P`. Then `Γ`
has a member `(β_p, g)`, where `β_p` is the component of `β` at `p` (`hodgeComponent`), `g ∈ M(ℚ_p)`
and `g μ(p)⁻¹ ∈ G(ℤ_p)`; that is, `g ∈ μ(p) M(ℤ_p)`. -/
theorem exists_frobenius_mem : ∃ g ∈ 𝐌, g * s ∈ 𝒢 ∧ (ϱ β, g) ∈ Γ := by
  -- The matrices `g` of `β⁻¹` and `g'` of `β` lie in `M(ℚ_p)`.
  have mem := igusa.mem_isogenyGroup
  have keeps := lift.mem_isometryGroup
  obtain ⟨Q, child, maps⟩ := exists_mapsTo_latticePairs initial igusa (inv_mem mem) (inv_mem keeps)
  obtain ⟨Q', parent, maps'⟩ := exists_mapsTo_latticePairs initial igusa mem keeps
  obtain ⟨g, -, link : P.IsHeckeMatrix β⁻¹ Q (𝔮 g)⟩ :=
    igusa.exists_isHeckeMatrix child (Commute.refl β).inv_left
  obtain ⟨g', hg', link' : P.IsHeckeMatrix β Q' (𝔮 g')⟩ := igusa.exists_isHeckeMatrix parent rfl
  -- The product `(1, g' g)` preserves the lattice pairs, so is integral. Hence the first factor
  -- lies in `Γ`.
  have product : (ϱ β, g') * (ϱ β⁻¹, g) ∈ (𝒢).prod 𝒢 := igusa.mem_prod_of_mapsTo
    (fun x hx ↦ by simpa only [mul_assoc] using maps' link' (maps link hx)) (by simp [one_mem])
  have pair : (ϱ β, g') ∈ Γ := (isCompact_prod e.isLargeCharacteristic_hodge).mem_stabilizer
    isClosed_closure product (maps' link') (maps link)
  -- Both `g'` and `s⁻¹` give the lattice at `ξ₀ β`.
  have same : s * g' ∈ 𝒢 := by simpa using (inv_mul_mem_of_mem_heckeMatrices
    igusa.inv_stepDown_mem_heckeMatrices ⟨c, Q', parent.isAbove, link'⟩)
  exact ⟨_, hg', (commute_stepDown hg').eq ▸ same, pair⟩

/-- Let `ρ`, `ξ₀`, `P` and the Frobenius element `β` be as in `exists_frobenius_mem`. Then for
some linear endomorphism `f` of the tangent space `𝔤₋₁ ⊗ ℚ_p`, all pairs of translations
`(exp z, exp (f z))` lie in the stabiliser `Γ` of the set of lattice pairs. -/
theorem exists_forall_translation_mem : ∃ f : Matrix _ _ ℚ_[p],
    ∀ z, (e.hodge.translation z, e.hodge.translation (f *ᵥ z)) ∈ Γ := by
  -- The member `δ = (β_p, g)` of `Γ` commutes with `(s, s)`, and `δ (s, s)` is integral.
  have good := e.isLargeCharacteristic_hodge
  obtain ⟨g, hg, standard : g * s ∈ 𝒢, step⟩ := exists_frobenius_mem initial igusa lift
  set δ := (ϱ β, g)
  have commute : Commute (s, s) δ :=
    .prod (commute_of_mul_stepDown_mem igusa.step.2) (commute_stepDown hg)
  -- So it suffices to find members `γ` of `Γ` that move `s Λ` and fix the lattices of `δ ^ N`.
  suffices moves : ∀ y : Fin _ → ℤ_[p], ∃ γ ∈ Γ, (∀ N : ℕ, (δ ^ N)⁻¹ * γ * δ ^ N ∈ (𝒢).prod 𝒢) ∧
      s⁻¹ * ((e.hodge.translation (algebraMap _ _ ∘ y))⁻¹ * γ.1) * s ∈ 𝒢 from
    MinusculeChevalleyLattice.exists_forall_translation_mem good isClosed_closure.stabilizer step
      commute ⟨igusa.step.1, standard⟩ moves
  intro y
  -- An element `κ` of inertia moves `s Λ` to `exp(y) s Λ`. It gives an integral pair `(κ_p, k)` in
  -- `Γ`.
  obtain ⟨κ, hκ, below⟩ := exists_mem_placeInertia_conj_mem igusa.standard lift y
  have integral : κ ∈ T.integralGroup p := deckGroup_le_integralGroup hκ.1
  obtain ⟨Q, moved, maps⟩ := exists_mapsTo_latticePairs initial igusa
    (integralGroup_le_isogenyGroup integral) (placeInertia_le_isometryGroup hκ)
  obtain ⟨k, hk, link⟩ :=
    exists_isHeckeMatrix_of_mem_integralGroup integral igusa.isAbove moved.isAbove
  have unit : (ϱ κ, k) ∈ (𝒢).prod 𝒢 := ⟨hodgeComponent_mem_padicIntegralGroup integral, hk⟩
  have pair : (ϱ κ, k) ∈ Γ :=
    (isCompact_prod good).mem_stabilizer isClosed_closure (mul_mem unit unit)
      (maps link) (maps link)
  -- Its conjugate `γ` lies in `Γ`, and `γ₁` comes from inertia.
  refine ⟨_, pair, fun N ↦ ?_, below⟩
  set γ := (δ ^ N)⁻¹ * (ϱ κ, k) * δ ^ N
  have conj : γ ∈ Γ := mul_mem (mul_mem (inv_mem (pow_mem step N)) pair) (pow_mem step N)
  have first : γ.1 ∈ 𝒢 := by
    obtain ⟨inertial, -⟩ := ((e.conjInertia lift.1)^[N] ⟨κ, hκ⟩).2
    simpa [γ, δ, e.coe_conjInertia_iterate] using
      hodgeComponent_mem_padicIntegralGroup (deckGroup_le_integralGroup inertial)
  exact igusa.mem_prod_of_mapsTo (MulAction.mem_stabilizer_iff_mapsTo.1 conj).1 first

omit igusa
include standard

omit initial in
/-- Let `ρ` induce a Gauss place, with a Frobenius element `β` whose component at `p` lies in
`μ(p) M(ℤ_p)`. If `ψ_p` lies in the Levi subgroup `M(ℚ_p)`, then the translate `ξ₀ ψ` has an Igusa
lift, for the element `ψ⁻¹ β ψ`. -/
theorem exists_isIgusa_translate (levi : ϱ ψ ∈ 𝐌) :
    ∃ (c' : e.Chart) (P : c'.PeriodPoint C.ring), P.IsIgusa ((ξ₀).translate ψ) (ψ⁻¹ * β * ψ) := by
  -- The translate `ξ₀ ψ` is the image of the generic point under `ρ ψ`, and `ψ⁻¹ β ψ` is a
  -- Frobenius element at the place of `ρ ψ`.
  let ρ' := ρ.comp (toRingHom _ _ ψ)
  have power : (C.ring.comap ρ').IsFrobenius p (ψ⁻¹ * β * ψ) :=
    lift.isFrobenius.comap (by simp [mul_smul])
  -- As `ψ_p` lies in `M(ℚ_p)`, its component at `p` still lies in `μ(p) M(ℤ_p)`.
  have conj : e.localComponent (ψ⁻¹ * β * ψ) * e.stepDown p ∈ e.padicIntegralLevi p :=
    lift.conj_mul_stepDown_mem standard
      ((e.isHodgeProjection_padic.restrict_mem_levi_iff e.compactPart_hodge ⟨_, _⟩).1 levi)
  exact exists_isIgusa conj (by simp [lift.away_eq_one]) power
    (lift.comap_of_mul_stepDown_mem conj.1) (.map (c₀.J.isMarking_ξ ψ) ρ)

/-- Let `ξ₀` be the image of the generic point under an embedding `ρ` of the function field in `C`
that induces a Gauss place, with a Frobenius element `β` (`lift`) whose component at `p` lies in
`μ(p) M(ℤ_p)` (`standard`). Let each embedding in `C` that induces the same place be `ρ` followed by
an endomorphism of `C` that keeps its valuation ring (`initial`), as when `C` is the completed
algebraic closure. Then below the translate `ξ₀ ψ` by an isogeny `ψ` lies a period point whose basis
`X` is crystalline (`IsCrystalline`): for each isogeny `χ` the lattice of Fontaine and Laffaille at
`ξ₀ ψ χ` has the basis `X χ_p`. -/
theorem exists_isCrystalline_generic (hψ : ψ ∈ e.isogenyGroup) :
    ∃ (c' : e.Chart) (P : c'.PeriodPoint C.ring), P.IsCrystalline ((ξ₀).translate ψ) := by
  obtain ⟨_, P, igusa⟩ := exists_isIgusa_translate (ψ := 1) standard lift (by simp)
  replace igusa : P.IsIgusa ξ₀ β := by simpa using igusa
  obtain ⟨f, translate⟩ := exists_forall_translation_mem initial igusa lift
  -- Each lattice `t Λ` with `t ∈ M(ℚ_p)` is some `χ_p Λ`, and the matrix of `χ` lies in `M(ℚ_p)`.
  have partner (t) (ht : t ∈ 𝐌) : ∃ x ∈ (𝐌).prod 𝐌, x.1⁻¹ * t ∈ 𝒢 ∧ x ∈ P.latticePairs ξ₀ := by
    obtain ⟨χ, hχ, unit : t⁻¹ * ϱ χ ∈ 𝒢 ⊓ 𝐌⟩ :=
      exists_mul_hodgeComponent_mem (inv_mem (gradedAut_le_classStabilizer ht))
    have graded : ϱ χ ∈ 𝐌 := (mul_mem_cancel_left (inv_mem ht)).1 unit.2
    obtain ⟨c', P', igusa'⟩ := exists_isIgusa_translate standard lift graded
    obtain ⟨g, hg, link⟩ := igusa.exists_isHeckeMatrix igusa' (by simp [SemiconjBy, mul_assoc])
    exact ⟨(ϱ χ, g), ⟨graded, hg⟩, by simpa using (inv_mem unit).1,
      subset_closure ⟨χ, hχ, rfl, _, c', P', igusa', link⟩⟩
  -- So one matrix `a` takes each `χ_p Λ` to the lattice at `ξ₀ χ`.
  obtain ⟨a, -, all⟩ := exists_mem_levi_inducing e.isLargeCharacteristic_hodge isCompatiblePair
    e.compactPart_hodge partner fun z x ↦ (MulAction.mem_stabilizer_set.1 (translate z) x).2
  refine exists_isCrystalline_translate (a := a) (P := P) hψ fun χ hχ ↦ ?_
  obtain ⟨x, hx, near⟩ := all _ (hodgeComponent_mem_conjClassStabilizer χ)
  exact mem_heckeMatrices_of_mem_latticePairs igusa.isAbove hχ hx near

end

/-- **At a Gauss point the tower at `p` is crystalline.** Let `η` be a point of the tower over a
complete algebraically closed field `L`. Let it lie above an integral point `x` of a chart that
reduces to the generic point modulo `p`. Then below `η` lies a period point, on some chart, whose
basis `X` is crystalline (`IsCrystalline`): for each isogeny `ψ` the lattice of Fontaine and
Laffaille at `η ψ` has the basis `X ψ_p`. -/
theorem exists_isCrystalline_of_isGenericIdeal {η : T.Point L} {x : c.ring →+* L.ring}
    (above : η.IsAbove x) (generic : c.IsGenericIdeal ((IsLocalRing.maximalIdeal _).comap x)) :
    ∃ (c' : e.Chart) (P : c'.PeriodPoint L.ring), P.IsCrystalline η := by
  -- The point `η` is the image of the generic point under some `ℓ`. Move its place by a deck map
  -- `ι`, so that Frobenius lies in `μ(p) M(ℤ_p)`.
  obtain ⟨ℓ, multiple : (c.J.ξ.map ℓ).IsMultiple η, chart⟩ :=
    AffineChart.exists_isGauss_comap above generic
  obtain ⟨β, lift⟩ := e.exists_isCanonicalLift chart
  obtain ⟨ι, hι, standard⟩ := lift.exists_conj_mul_stepDown_mem
  have integral : ι ∈ T.integralGroup p := deckGroup_le_integralGroup hι
  -- Let `C` complete the algebraic closure of the function field at the new place.
  obtain ⟨C, ρ, place, initial⟩ := exists_initial_embedding (ℓ.comp (toRingHom _ _ ι))
  have lift' : e.IsCanonicalLift (C.ring.comap ρ) (ι⁻¹ * β * ι) :=
    place ▸ lift.comap_of_mem_deckGroup hι
  obtain ⟨_, P, crystalline : P.IsCrystalline ((c.J.ξ.map ρ).translate ι⁻¹)⟩ :=
    exists_isCrystalline_generic standard (initial <| ·.trans place) lift'
      (inv_mem (integralGroup_le_isogenyGroup integral))
  -- It maps to the field of `η` by some `f`. This translate maps to the image of the generic point
  -- under `f ρ ι⁻¹ = ℓ`.
  obtain ⟨f, eq⟩ := initial rfl
  obtain rfl : (f.rationalize.comp ρ).comp (toRingHom _ _ ι⁻¹) = ℓ := RingHom.ext (by simp [eq])
  have image : ((c.J.ξ.map (f.rationalize.comp ρ)).translate ι⁻¹).IsMultiple η :=
    .trans (.map (c.J.isMarking_ξ ι⁻¹) (f.rationalize.comp ρ)) multiple
  exact ⟨_, _, crystalline.map f image.symm⟩

end Chart.PeriodPoint

end HermitianDatum.CongruenceTower.DeRhamPrime

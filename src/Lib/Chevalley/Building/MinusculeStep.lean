import Lib.Chevalley.Building.Valued
import Lib.Chevalley.Group.CocharacterConjugacy
import Lib.Chevalley.RootSystem.ReflectionGroup
import Lib.Valuation.Discrete.Order

/-!
# The Cartan decomposition by minuscule steps

This file proves the Cartan decomposition for the adjoint group `G` of a split semisimple Lie
algebra (`ChevalleyLattice`) that has a minuscule cocharacter `μ` (all roots take the values
`0, ± 1` on it) nontrivial on every simple factor. Let `F` be a field with a discrete valuation ring
`O` whose uniformiser is a large prime `p`, and `K = G(O)`. The cosets `g K` are vertices of the
building, and `K` is the origin. Vertices are lattices: `g K` is the lattice `𝐋 g` spanned by the
columns of `g`, a coset of `GLₙ(O)`. The `ν(p) K` form the standard apartment, its translate by `a`
is the apartment of `a`, and `a ν(p) K` is the vertex `ν` of that apartment. The vertex
`k ν(p) K` with `k ∈ K` has type `ν`; a minuscule step leads from `g K` to `g η(p) K`, with `η`
minuscule.

Every vertex is moved into the standard apartment by an element that fixes both `K` and `μ(p)⁻¹ K`
(`IsLargeCharacteristic.cartan_decomposition`): by the Iwasawa decomposition this property is
preserved by minuscule steps, and these suffice to reach all vertices. Let a semilinear map `b σ`
take `μ(p)⁻¹ K` to the origin. It keeps relative positions. This gives a case of the invariance of
the Kottwitz invariant (the type modulo coroots) under twisted conjugation: if `g⁻¹ b σ(g) = u μ(p)`
with `g ∈ G(F)` and `p u` integral, then `u ∈ K` (`mem_integralGroup_of_sigmaConj_eq`, used in
`Lib.Chevalley.Torus.StableLattice`). If `b σ` takes a vertex to a neighbour, this edge and the
first one lie in one apartment and have the same type (`exists_apartment`, `exists_sigmaConj_mem`,
used in `New.Period`).

Reference: Kisin, *Mod p points on Shimura varieties of abelian type*, 2017, 1.2.1–1.2.2;
Bruhat–Tits, *Groupes réductifs sur un corps local I*, 1972, Prop. 2.3.1, Thm 7.4.18 (i).
-/

open Matrix IsLocalRing QuotientGroup

namespace ChevalleyLattice

variable {n : ℕ} {H : ChevalleyLattice n} {ν μ η ρ : Fin H.rank → ℤ}
  {F : Type} [Field F] {O : ValuationSubring F} {a a' γ g b : GL (Fin n) F}

/-! ### Minuscule cocharacters -/

/-- Let `μ` and `η` be minuscule coweights, with `δ + μ` conjugate to `δ + η` under the Weyl group.
Then `μ` is carried to `η` by a product of reflections in roots that vanish on `δ` and `μ + η`. -/
theorem exists_mem_weylGroup_perp_apply_eq (hμ : μ ∈ H.minuscule) (hη : η ∈ H.minuscule) {δ}
    {w : H.weylGroup} (eq : w (δ + μ) = δ + η) :
    ∃ z ∈ H.reflectionGroup (H.wt ⁻¹' ↑(AddSubgroup.perp δ ⊓ .perp (μ + η))), z μ = η := by
  -- Move `μ` by `z` to the side of `η`, for all walls through `δ` and `μ + η`.
  set Λ := AddSubgroup.perp δ ⊓ .perp (μ + η)
  obtain ⟨z, hz, nonneg⟩ := H.exists_mem_reflectionGroup_sameSide μ η (H.wt ⁻¹' Λ)
  have sum : z μ + z η = μ + η := by
    rw [← map_add, apply_eq_self_of_degree_eq_zero hz fun _ ↦ And.right]
  have fixed : z δ = δ := apply_eq_self_of_degree_eq_zero hz fun _ ↦ And.left
  -- A wall between `δ + η` and `δ + z μ` has the degrees `1, -1, 0` on `η, z μ, δ`, so it would be
  -- among these.
  have apart : H.SameSide (δ + η) (δ + z μ) := fun i _ pos ↦ le_of_not_gt fun neg ↦ by
    have both := congr(H.degree $sum i)
    have bound {τ} (hτ : τ ∈ H.minuscule) := abs_le.1 (hτ i)
    obtain ⟨zero, zero', high, low⟩ : H.degree δ i = 0 ∧ H.degree (μ + η) i = 0 ∧
        0 < H.degree η i ∧ H.degree (z μ) i < 0 := by
      simp only [map_add, Pi.add_apply] at *
      grind [bound hμ, bound hη, bound (apply_mem_minuscule z hμ), bound (apply_mem_minuscule z hη)]
    exact low.not_ge (nonneg i ⟨zero, zero'⟩ high)
  -- So both lie in one closed chamber, which meets each orbit only once.
  have moves : (z * w⁻¹) (δ + η) = δ + z μ := by simp [← eq, fixed]
  exact ⟨z, hz, add_left_cancel (apart.eq_of_apply_eq moves).symm⟩

/-- Suppose that some minuscule cocharacter is nontrivial on every simple factor. Then some sum of
minuscule cocharacters is regular, that is, vanishes on no root. -/
theorem exists_isRegular_mem_closure (hμ : μ ∈ H.minuscule) (noncompact : H.compactPart ℂ μ = ⊥) :
    ∃ ρ ∈ AddSubgroup.closure H.minuscule, H.IsRegular ρ := by
  -- No root vanishes on the group `A` of these sums, as none vanishes on all conjugates of `μ`.
  set A := AddSubgroup.closure H.minuscule
  let root (i : {i // H.wt i ≠ 0}) : A →ₗ[ℤ] ℤ :=
    .proj i.1 ∘ₗ H.degree ∘ₗ A.subtype.toIntLinearMap
  have nonzero (i) : ∃ η, root i η ≠ 0 :=
    have ⟨w, moved⟩ := exists_degree_apply_ne_zero noncompact i.2
    ⟨⟨w μ, AddSubgroup.subset_closure (apply_mem_minuscule w hμ)⟩, moved⟩
  obtain ⟨ρ, regular⟩ := Module.Dual.exists_forall_apply_ne_zero root nonzero
  exact ⟨ρ, ρ.2, fun i hi ↦ regular ⟨i, hi⟩⟩

/-! ### The Cartan decomposition -/

-- Notation: the lattice spanned by the columns of `g`, as the coset `g GLₙ(O)`.
local notation "𝐋" g:max => QuotientGroup.mk (s := Subring.generalLinear (Fin n) O.toSubring) g

/-- Two elements of `G(F)` with the same lattice differ by an element of `K`. -/
theorem inv_mul_mem_integralGroup {x} (hx : x ∈ H.identityComponent F)
    (hg : g ∈ H.identityComponent F) (same : 𝐋 x = 𝐋 g) : x⁻¹ * g ∈ H.integralGroup O :=
  Subgroup.mem_inf.2 ⟨mul_mem (inv_mem hx) hg, QuotientGroup.eq.1 same⟩

/-- If `σ` maps `O` into itself, the map `b σ` acts on lattices. -/
theorem mk_mul_map_eq {σ : F →+* F} (integral : ∀ a ∈ O, σ a ∈ O) (same : 𝐋 γ = 𝐋 g) :
    𝐋 (b * γ.map σ) = 𝐋 (b * g.map σ) :=
  QuotientGroup.eq.2 <| by
    simpa [mul_assoc] using Subring.map_mem_generalLinear (QuotientGroup.eq.1 same) σ integral

variable [Algebra ℚ F] {p : ℕ} [Fact p.Prime]

-- Notation: the value `ν(p)`.
local notation:max ν:max "⟮p⟯" => (cocharacterAtPrime p H ν : GL (Fin n) F)

variable (H O μ p) in
/-- The edge stabiliser: the elements of `K = G(O)` that also fix the vertex `μ(p)⁻¹ K`, that is,
`K ∩ μ(p)⁻¹ K μ(p)`. For minuscule `μ` it is the parahoric subgroup that fixes the edge, that is,
the segment in the building from the origin to that vertex. -/
noncomputable def edgeStabilizer : Subgroup (GL (Fin n) F) :=
  H.integralGroup O ⊓ (H.integralGroup O).comap (MulAut.conj μ⟮p⟯).toMonoidHom

variable [IsDiscreteValuationRing O] (hO : H.IsLargeCharacteristic O) (hp : Irreducible (p : O))
include hO hp

/-- **A minuscule step stays in an apartment.** Let `μ` and `η` be minuscule, let `a` fix the edge
from `K` to `μ(p)⁻¹ K`, and let `g ∈ G(F)` be the vertex `ν` of the apartment of `a`. Then `g` and
`g η(p)` are the vertices `ν` and `ν + w η` of the apartment of some `a'` that fixes the edge, for
some `w` in the Weyl group. -/
theorem IsLargeCharacteristic.exists_apartment_of_minuscule_neighbor (hμ : μ ∈ H.minuscule)
    (hη : η ∈ H.minuscule) (ha : a ∈ H.edgeStabilizer μ O p)
    (hg : g ∈ H.identityComponent F) (vertex : 𝐋 (a * ν⟮p⟯) = 𝐋 g) :
    ∃ a' ∈ H.edgeStabilizer μ O p, ∃ w : H.weylGroup,
      𝐋 (a' * ν⟮p⟯) = 𝐋 g ∧ 𝐋 (a' * (ν + w η)⟮p⟯) = 𝐋 (g * η⟮p⟯) := by
  -- The step leads to `a ν(p) u (w η)(p)`, where `u` preserves the filtrations of the directions
  -- `ν` and `μ + ν` from the ends of the edge to `ν(p)`.
  have apart : H.SameSide ν (μ + ν) := fun i _ pos ↦ by
    rw [map_add, Pi.add_apply]
    linarith [abs_le.1 (hμ i)]
  obtain ⟨u₀, ⟨inner, short, long⟩, w, stop⟩ := hO.exists_iwasawa_of_minuscule hp hη apart <|
    inv_mul_mem_integralGroup (mul_mem ha.1.1 cocharacter_mem_classStabilizer) hg vertex
  set u := u₀.map O.subtype
  -- So `u` fixes the vertices `-ν` and `-(μ + ν)`, its conjugate by `ν(p)` fixes both ends, and
  -- `a'` is `a` times this conjugate.
  have edge : ν⟮p⟯ * u * ν⟮p⟯⁻¹ ∈ H.edgeStabilizer μ O p :=
    ⟨hO.conj_mem_integralGroup inner short.2, by
      simpa [cocharacter_add, mul_assoc] using hO.conj_mem_integralGroup (p := p) inner long.2⟩
  refine ⟨_, mul_mem ha edge, w, ?_, ?_⟩
  · rw [← vertex]
    simpa [mul_assoc] using mk_mul_of_mem (a * ν⟮p⟯) (map_subtype_mem_integralGroup inner).2
  · simpa [QuotientGroup.eq, cocharacter_add, mul_assoc] using stop.2

variable (hμ : μ ∈ H.minuscule) (noncompact : H.compactPart ℂ μ = ⊥)
include hμ noncompact

/-- **Cartan decomposition.** Let `μ` be minuscule and nontrivial on every simple factor. The
lattice of an automorphism `g` over `F` is that of `a ν(p)`, for a cocharacter `ν` and an `a ∈ K`
that fixes `μ(p)⁻¹ K`. So the edge from the origin to `μ(p)⁻¹ K` and any vertex lie in one
apartment. -/
theorem IsLargeCharacteristic.cartan_decomposition (hg : g ∈ H.autGroup F) :
    ∃ a ∈ H.edgeStabilizer μ O p, ∃ ν, 𝐋 (a * ν⟮p⟯) = 𝐋 g := by
  -- Take a regular sum `ρ` of minuscule cocharacters, and a common denominator `p ^ r` of the image
  -- of the coweight `1` under `g⁻¹`. For some basis `g k⁻¹` of the lattice, `y = g k⁻¹ (r ρ)(p)⁻¹`
  -- is a vertex `t K = ν(p) K` of the standard apartment.
  obtain ⟨ρ, hρ, regular⟩ := exists_isRegular_mem_closure hμ noncompact
  let x := g⁻¹.1 *ᵥ H.coweight F 1
  obtain ⟨r, clears : ∀ i, p ^ r * x i ∈ O⟩ := (Filter.eventually_all.2 fun i ↦
    FunctionField.eventually_pow_mul_mem (O.valuation_lt_one_of_irreducible hp) (x i)).exists
  obtain ⟨k, hk, t, ht, far⟩ :=
    hO.exists_cocharacter_mul_mem_integralGroup regular (inv_mem hg)
      (c := (IsUnit.natCast p).unit ^ r) (pow_mem (natCast_mem O p) r) clears
  rw [← zpow_natCast, ← cocharacter_smul, natCast_zsmul] at far
  let y := g * k⁻¹ * (r • ρ)⟮p⟯⁻¹
  replace far : y⁻¹ * t ∈ H.integralGroup O := by simpa [y] using far
  have inner : y ∈ H.identityComponent F := by
    simpa [mul_mem_cancel_right (torus_le_identityComponent ht)] using far.1
  obtain ⟨ν, order : ν⟮p⟯⁻¹ * t ∈ H.integralGroup O⟩ :=
    hO.exists_inv_cocharacter_mul_mem (ϖ := (IsUnit.natCast p).unit) ht
      fun _ ↦ O.exists_valuation_eq_zpow hp
  -- The claim for `y τ(p)` holds at `τ = 0` and is preserved by minuscule steps, which lead to
  -- `r ρ`.
  let P (τ) := ∃ a ∈ H.edgeStabilizer μ O p, ∃ ν, 𝐋 (a * ν⟮p⟯) = 𝐋 (y * τ⟮p⟯)
  have start : P 0 := ⟨1, one_mem _, ν, by
    simpa [QuotientGroup.eq, cocharacter_zero, mul_assoc] using (mul_mem order (inv_mem far)).2⟩
  have step {τ η} (hη : η ∈ H.minuscule) : P τ → P (τ + η) := fun ⟨a, ha, ν, vertex⟩ ↦ by
    obtain ⟨a', ha', w, -, stop⟩ := hO.exists_apartment_of_minuscule_neighbor hp hμ hη ha
      (mul_mem inner cocharacter_mem_classStabilizer) vertex
    exact ⟨a', ha', _, stop.trans (by simp [cocharacter_add, mul_assoc])⟩
  have stop : P (r • ρ) := AddSubgroup.closure_induction_right start (fun _ _ _ ↦ step)
    (fun _ _ _ hη ↦ step (neg_mem_minuscule hη)) (nsmul_mem hρ r)
  simpa [P, y, mk_mul_of_mem g (inv_mem hk)] using stop

/-- **A neighbour lies in the same apartment.** Let `γ` and `g` be automorphisms, and let the
lattice of `g` lie in `p⁻¹ L`, where `L` is the lattice of `γ`. Then these lattices are two vertices
`ν` and `ν + η`, with `η` minuscule, of the apartment of some `a` that fixes the edge from `K` to
`μ(p)⁻¹ K`. -/
theorem IsLargeCharacteristic.exists_apartment_of_smul_mem (hγ : γ ∈ H.autGroup F)
    (hg : g ∈ H.autGroup F) (near : (p : F) • (γ⁻¹ * g).1 ∈ O.matrix) :
    ∃ a ∈ H.edgeStabilizer μ O p, ∃ ν, ∃ η ∈ H.minuscule,
      𝐋 (a * ν⟮p⟯) = 𝐋 γ ∧ 𝐋 (a * (ν + η)⟮p⟯) = 𝐋 g := by
  -- Let `x = a ν(p)` have the lattice `L`. Seen from `x`, the lattice of `g` has some type `η`.
  obtain ⟨a, ha, ν, vertex⟩ := hO.cartan_decomposition hp hμ noncompact hγ
  set x := a * ν⟮p⟯
  have hx : x ∈ H.identityComponent F := mul_mem ha.1.1 cocharacter_mem_classStabilizer
  obtain ⟨e, ⟨he, -⟩, η, second : 𝐋 (e * η⟮p⟯) = 𝐋 (x⁻¹ * g)⟩ :=
    hO.cartan_decomposition hp hμ noncompact (mul_mem (inv_mem hx.1) hg)
  -- So the two lattices are those of `x e` and `x e η(p)`.
  have start : 𝐋 (x * e) = 𝐋 γ := (mk_mul_of_mem x he.2).trans vertex
  have stop : 𝐋 (x * e * η⟮p⟯) = 𝐋 g := by simpa [mul_assoc] using congr(x • $second)
  -- Then `η(p)` and `γ⁻¹ g` differ by integral factors on both sides, so `η` is minuscule.
  have left : (x * e)⁻¹ * γ ∈ O.generalLinear _ := QuotientGroup.eq.1 start
  have right : g⁻¹ * (x * e * η⟮p⟯) ∈ O.generalLinear _ := QuotientGroup.eq.1 stop.symm
  have hη : η ∈ H.minuscule := (smul_cocharacter_mem_iff hp).1 <| by
    simpa [← Units.val_mul, mul_assoc, -Units.val_mul] using
      mul_mem (mul_mem left.1 near) right.1
  -- A minuscule step stays in an apartment.
  obtain ⟨a', ha', w, fixes, step⟩ := hO.exists_apartment_of_minuscule_neighbor hp hμ hη ha
    (mul_mem hx he.1) (vertex.trans start.symm)
  exact ⟨a', ha', ν, w η, apply_mem_minuscule w hη, fixes.trans start, step.trans stop⟩

/-! ### Twisted conjugation

Let `σ` be an endomorphism of `F` that maps `O` into itself, and let `b ∈ K μ(p)`. So the map `b σ`
of the building takes the vertex `μ(p)⁻¹ K` to the origin. -/

variable {σ : F →+* F} (integral : ∀ a ∈ O, σ a ∈ O)
  (hb : H.IsInPosition O (IsUnit.natCast p).unit b μ)
include integral hb

omit hμ noncompact in
/-- The map `b σ` keeps relative positions. So it takes the vertex `ν` of an apartment through the
edge from the origin to `-μ` to a vertex whose type `ρ` is conjugate to `ν + μ`. -/
theorem IsLargeCharacteristic.exists_weylGroup_apply_eq_add (ha : a ∈ H.edgeStabilizer μ O p)
    (ha' : a' ∈ H.integralGroup O) (source : 𝐋 (a * ν⟮p⟯) = 𝐋 g)
    (target : 𝐋 (a' * ρ⟮p⟯) = 𝐋 (b * g.map σ)) : ∃ w : H.weylGroup, w (ν + μ) = ρ := by
  -- The element `a'⁻¹ b σ(a) μ(p)⁻¹` of `K` carries the vertex `ν + μ` to `ρ`.
  refine hO.exists_weylGroup_apply_eq hp
    (mul_mem (inv_mem ha') (mul_mem hb (map_mem_integralGroup_of_forall integral ha.2))) ?_
  simpa [add_comm ν, cocharacter_add, mul_assoc] using
    QuotientGroup.eq.1 (target.trans (mk_mul_map_eq integral source.symm))

/-- A case of the invariance of the Kottwitz invariant under `σ`-conjugation. Let `μ` be minuscule
and nontrivial on every simple factor, `K = G(O)` and `b ∈ K μ(p)`. Let `g⁻¹ b σ(g) = u μ(p)` for
some `g ∈ G(F)`. If `p u` is integral, then `u ∈ K`. -/
theorem IsLargeCharacteristic.mem_integralGroup_of_sigmaConj_eq {u} (hg : g ∈ H.identityComponent F)
    (eq : g * u * μ⟮p⟯ = b * g.map σ) (near : (p : F) • u.1 ∈ O.matrix) :
    u ∈ H.integralGroup O := by
  -- Let `g` have the type `ν`. Two steps `η` and `w₂ μ` lead from `g` to its image under `b σ`.
  have inner : g * u ∈ H.identityComponent F := by
    rw [← mul_mem_cancel_right cocharacter_mem_classStabilizer, eq]
    exact mul_mem hb.mem_identityComponent (map_mem_identityComponent σ hg)
  obtain ⟨a₁, ha₁, ν, η, hη, start : 𝐋 (a₁ * ν⟮p⟯) = 𝐋 g,
      middle : 𝐋 (a₁ * (ν + η)⟮p⟯) = 𝐋 (g * u)⟩ :=
    hO.exists_apartment_of_smul_mem hp hμ noncompact hg.1 inner.1 (by rwa [inv_mul_cancel_left])
  obtain ⟨a₂, ha₂, w₂, -, stop⟩ :=
    hO.exists_apartment_of_minuscule_neighbor hp hμ hμ ha₁ inner middle
  have image : 𝐋 (a₂ * (ν + η + w₂ μ)⟮p⟯) = 𝐋 (b * g.map σ) := eq ▸ stop
  obtain ⟨w, same : w (ν + μ) = ν + η + w₂ μ⟩ :=
    hO.exists_weylGroup_apply_eq_add hp integral hb ha₁ ha₂.1 start image
  -- The Weyl group moves coweights by coroots. So the first step is a sum of coroots, hence zero.
  have coroot : η ∈ H.corootLattice := by
    rw [show η = w (ν + μ) - (ν + μ) - (w₂ μ - μ) by rw [same]; abel]
    exact sub_mem (apply_sub_mem_corootLattice w _) (apply_sub_mem_corootLattice w₂ μ)
  obtain rfl : η = 0 := eq_zero_of_mem_corootLattice_of_mem_minuscule coroot hη
  have same : 𝐋 g = 𝐋 (g * u) := by rw [← start, ← middle, add_zero]
  simpa using inv_mul_mem_integralGroup hg inner same

-- The lattice `L` of an automorphism `γ` satisfies `p b σ(L) ⊆ L`.
variable (hγ : γ ∈ H.autGroup F) (near : (p : F) • (γ⁻¹ * (b * γ.map σ)).1 ∈ O.matrix)
include hγ near

/-- **Two edges lie in one apartment.** Let `μ` be minuscule and nontrivial on every simple factor,
`K = G(O)` and `b ∈ K μ(p)`. Let the columns of an automorphism `γ` span a lattice `L` with
`p b σ(L) ⊆ L`. Then some `a` that fixes the edge from `K` to `μ(p)⁻¹ K` carries two vertices
`δ(p) K` and `(δ + z μ)(p) K` of the standard apartment to `L` and `b σ(L)`. Here `z` is a product
of reflections in roots that vanish on `δ` and `μ + z μ`. So for each integral lift `s` of `z`, the
two lattices are those of `a δ(p) s` and `a δ(p) s μ(p)`. -/
theorem IsLargeCharacteristic.exists_apartment :
    ∃ a ∈ H.edgeStabilizer μ O p, ∃ δ, ∃ z : H.weylGroup,
      z ∈ H.reflectionGroup (H.wt ⁻¹' ↑(AddSubgroup.perp δ ⊓ .perp (μ + z μ))) ∧
      ∀ s ∈ O.generalLinear _, H.Induces s z →
      𝐋 (a * (δ⟮p⟯ * s)) = 𝐋 γ ∧ 𝐋 (a * (δ⟮p⟯ * s * μ⟮p⟯)) = 𝐋 (b * γ.map σ) := by
  -- Put `L` and its neighbour `b σ(L)` into an apartment, at `δ` and `δ + η`.
  obtain ⟨a, ha, δ, η, hη, start, stop⟩ := hO.exists_apartment_of_smul_mem hp hμ noncompact hγ
    (mul_mem hb.mem_identityComponent.1 (hγ.map σ)) near
  -- As `b σ` keeps relative positions, `η` is conjugate to `μ`.
  obtain ⟨w, conjugate : w (δ + μ) = δ + η⟩ :=
    hO.exists_weylGroup_apply_eq_add hp integral hb ha ha.1 start stop
  obtain ⟨z, hz, rfl : z μ = η⟩ := exists_mem_weylGroup_perp_apply_eq hμ hη conjugate
  refine ⟨a, ha, δ, z, hz, fun s hs induces ↦ ⟨?_, ?_⟩⟩
  · rw [← mul_assoc, mk_mul_of_mem _ hs, start]
  · rw [mul_assoc _ s, induces.mul_cocharacter, ← mul_assoc _ _ s, ← cocharacter_add,
      ← mul_assoc, mk_mul_of_mem _ hs, stop]

/-- Let `μ` be minuscule and nontrivial on every simple factor, `K = G(O)` and `b ∈ K μ(p)`. Let the
columns of an automorphism `γ` span a lattice `L` with `p b σ(L) ⊆ L`. Then `b σ` moves `L` by a
step of type `μ`: the columns of some automorphism `h` with `h⁻¹ b σ(h) ∈ K μ(p)` span `b σ(L)`. -/
theorem IsLargeCharacteristic.exists_sigmaConj_mem : ∃ h ∈ H.autGroup F,
    H.IsInPosition O (IsUnit.natCast p).unit (h⁻¹ * b * h.map σ) μ ∧
      𝐋 h = 𝐋 (b * γ.map σ) := by
  -- The two lattices are those of `x` and `h = x μ(p)`, for some `x = a δ(p) s` in `G(F)`.
  obtain ⟨a, ⟨ha, -⟩, δ, z, -, frames⟩ :=
    hO.exists_apartment hp hμ noncompact integral hb hγ near
  obtain ⟨s, hs, induces⟩ := hO.exists_mem_integralGroup_induces z
  obtain ⟨start, stop⟩ := frames s hs.2 induces
  rw [← mul_assoc a] at stop
  set x := a * (δ⟮p⟯ * s)
  set h := x * μ⟮p⟯
  have hx : x ∈ H.identityComponent F :=
    mul_mem ha.1 (mul_mem cocharacter_mem_classStabilizer hs.1)
  have hh : h ∈ H.identityComponent F := mul_mem hx cocharacter_mem_classStabilizer
  -- The matrix in question is `h⁻¹ b σ(x)`, and `h` and `b σ(x)` both span `b σ(L)`.
  have same : 𝐋 h = 𝐋 (b * x.map σ) := stop.trans (mk_mul_map_eq integral start.symm)
  refine ⟨h, hh.1, ?_, stop⟩
  rw [IsInPosition, map_mul, map_cocharacterAtPrime, ← mul_assoc, mul_inv_cancel_right, mul_assoc]
  exact inv_mul_mem_integralGroup hh
    (mul_mem hb.mem_identityComponent (map_mem_identityComponent σ hx)) same

end ChevalleyLattice

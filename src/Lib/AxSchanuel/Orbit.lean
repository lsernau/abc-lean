import Lib.AxSchanuel.RationalFunction
import Lib.Derivation.Taylor

/-!
# Functions on the orbit of a patch

This file builds the differential ring in which the Ax–Schanuel theorem is proved. In algebraic
terms (`DensePatch`), `A` is a ring of functions on a covering space, with group `G`, of an
algebraic base, and `M` a ring of functions on a *patch* in it: a holomorphic image of a domain,
such as a curve, that is Zariski dense in the base. Let `τ` be a representation of `G` with
irreducible Zariski closure. The families `γ ↦ γ a`, for `a ∈ A`, that are rational functions of
`τ γ` form a differential ring (`Monodromy.translates`), which holds the equations of the Hodge
filtration (`IsEquivariantProjection.exists_translates_mul_eq`).

The main result is that only its zero vanishes on all translates of the patch
(`DensePatch.restrictOrbit_injective`). The proof compares transcendence degrees over `ℂ`, `A` and
`M` (`trdeg_le_add`, `trdeg_translates_le`), by Artin's lemma and two assumptions in `DensePatch`:
Taylor's theorem, and Siegel's theorem that the invariant quotients on a base of dimension `d` have
a transcendence degree at most `d`.
`Lib.AxSchanuel.Moderate` supplies the example, and `Lib.AxSchanuel.LieAlgebra` reads the result.

Reference: cf. Kolchin, *Galois theory of differential fields*, 1953 (strongly normal extensions).
-/

open Matrix Module Set
open scoped Cardinal

noncomputable section

/-- **Artin's lemma** for algebraic independence: if a family `x` in `F` is independent over a field
that contains the invariants of `G`, then the functions `g ↦ g • x i` are independent over `F`. -/
theorem AlgebraicIndependent.smul_of_isInvariant {k F G ι : Type*} [Field k] [Field F] [Algebra k F]
    [Group G] [MulSemiringAction G F] [Algebra.IsInvariant k F G] {x : ι → F}
    (free : AlgebraicIndependent k x) : AlgebraicIndependent F fun i (g : G) ↦ g • x i := by
  rw [algebraicIndependent_iff_linearIndependent_monomials] at free ⊢
  convert FixedPoints.linearIndependent_smul (G := G) free using 2 with m
  ext g
  simp [Finsupp.prod, Finset.smul_prod', smul_pow']

/-- Taylor's theorem holds at the point `x` for the derivations `δ i`: a function is zero if it
vanishes at `x` with all its derivatives. That is, if a set of functions that vanish at `x` is
stable under the `δ i`, then all its members are zero. -/
def Derivation.IsTaylorPoint {A ι : Type} [CommRing A] [Algebra ℂ A] (δ : ι → Derivation ℂ A A)
    (x : A →ₐ[ℂ] ℂ) : Prop :=
  ∀ S : Set A, (∀ a ∈ S, x a = 0 ∧ ∀ i, δ i a ∈ S) → ∀ a ∈ S, a = 0

/-- Taylor's theorem passes to a differential subring, embedded by `f`. -/
theorem Derivation.IsTaylorPoint.comp {A B ι : Type} [CommRing A] [Algebra ℂ A] [CommRing B]
    [Algebra ℂ B] {δ : ι → Derivation ℂ A A} {x} (hδ : IsTaylorPoint δ x) {f : B →ₐ[ℂ] A}
    (injective : Function.Injective f) {δ' : ι → Derivation ℂ B B}
    (commute : ∀ i b, f (δ' i b) = δ i (f b)) : IsTaylorPoint δ' (x.comp f) := by
  refine fun S stable b hb ↦ (map_eq_zero_iff f injective).1 (hδ (f '' S) ?_ _ ⟨b, hb, rfl⟩)
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨zero, derivative⟩ := stable c hc
  exact ⟨zero, fun i ↦ ⟨_, derivative i, commute i c⟩⟩

variable {G A M σ n : Type} [Group G] [CommRing A] [Algebra ℂ A] [MulSemiringAction G A]
  [CommRing M] [Algebra ℂ M] [Fintype σ] [Fintype n] [DecidableEq n] {τ : G →* Matrix n n ℂ}

namespace Monodromy

/-- An action on a domain extends to the field of fractions. -/
scoped instance [IsDomain A] : MulSemiringAction G (FractionRing A) :=
  IsFractionRing.mulSemiringAction G A _

variable [SMulCommClass G ℂ A]

/-- The extension of a complex linear action is complex linear. -/
scoped instance [IsDomain A] : SMulCommClass G ℂ (FractionRing A) :=
  IsFractionRing.smulCommClass G ℂ A ℂ _

variable (A τ) in
/-- The rational functions of the form `γ ↦ γ • a`. They stand for the functions `a` on a covering
space whose translate `γ • a` is a rational function of the monodromy matrix `τ γ`, with
coefficients in `A`. An example is the coordinate `z` of the upper half plane, with the translates
`(a z + b) / (c z + d)`. -/
def translates : Subalgebra ℂ (RationalFunction A τ) :=
  ⨅ γ : G, AlgHom.equalizer (value γ) ((MulSemiringAction.toAlgHom ℂ A γ).comp (value 1))

theorem mem_translates {φ} : φ ∈ translates A τ ↔ ∀ γ, value γ φ = γ • value 1 φ :=
  Algebra.mem_iInf

/-- The group acts on `translates` by right translation. It takes the member given by `a` to the
member given by `g • a`. -/
instance : MulSemiringAction G (translates A τ) :=
  have : IsInvariantSubring G (translates A τ).toSubring := ⟨fun g φ hφ ↦
    mem_translates.2
      fun γ ↦ by simp only [value_smul, mem_translates.1 hφ (_ * g), mul_smul, one_smul]⟩
  inferInstanceAs (MulSemiringAction G (translates A τ).toSubring)

/-- The family of the translates of a function `a` is determined by `a`. -/
theorem value_one_injective : Function.Injective ((value 1).comp (translates A τ).val) :=
  (injective_iff_map_eq_zero _).2 fun φ (zero : value 1 φ.1 = 0) ↦ by
    ext γ
    simp [mem_translates.1 φ.2 γ, zero]

/-- **Artin's lemma** for translates: if the functions given by the `y i` are algebraically
independent over the field of invariant quotients, then the families of their translates are
independent over `A`. -/
theorem algebraicIndependent_translates [IsDomain A] {ι : Type} {y : ι → translates A τ}
    (free : AlgebraicIndependent (FixedPoints.subfield G (FractionRing A))
      fun i ↦ algebraMap A (FractionRing A) (value 1 (y i).1)) :
    AlgebraicIndependent A ((translates A τ).val ∘ y) := by
  -- The value of `y i` at `g` is the translate by `g` of its value at `1`. So these values are
  -- independent over the field `K` of fractions, and hence over `A`.
  let K := FractionRing A
  have translate (i g) :
      g • algebraMap A K (value 1 (y i).1) = algebraMap A K (value g (y i).1) := by
    rw [mem_translates.1 (y i).2 g, algebraMap.smul']
  have over_K : AlgebraicIndependent K fun i (g : G) ↦ algebraMap A K (value g (y i).1) := by
    simpa only [K, translate] using free.smul_of_isInvariant (G := G)
  have over_A : AlgebraicIndependent A fun i (g : G) ↦ value g (y i).1 :=
    over_K.of_ringHom_of_comp_eq _ ((algebraMap A K).compLeft G) (IsFractionRing.injective A K) rfl
  exact over_A.of_comp (rational A τ).val

end Monodromy

open Monodromy

omit [Algebra ℂ A] in
/-- The invariance of a quotient, written without denominators. -/
theorem FractionRing.smul_div_eq_iff [IsDomain A] {g : G} {a b : A} (hb : b ≠ 0) :
    g • (algebraMap A (FractionRing A) a / algebraMap A _ b) = algebraMap A _ a / algebraMap A _ b ↔
      g • a * b = a * g • b := by
  rw [← (IsFractionRing.injective A (FractionRing A)).eq_iff]
  simp [smul_div₀', algebraMap.smul', div_eq_div_iff, smul_eq_zero_iff_eq, hb]

/-- A *patch* in a covering space of an algebraic base is a holomorphic map to it from a connected
manifold, for example a holomorphic curve. This is the algebraic form of a patch whose projection to
the base is Zariski dense. The ring `A`, on which the covering group `G` acts, stands for functions
on a connected covering space of an open subset of `ℂ^σ`, with a growth condition, and `M` for the
holomorphic functions on the manifold. Taylor's and Siegel's theorems are assumed, as fields; no
field gives the value of `partialDeriv i (ξ j)`. -/
structure DensePatch (G A M σ : Type) [Group G] [CommRing A] [IsDomain A] [Algebra ℂ A]
    [MulSemiringAction G A] [SMulCommClass G ℂ A] [CommRing M] [Algebra ℂ M] [Fintype σ] where
  /-- The coordinates of the base. -/
  ξ : σ → A
  /-- Derivations that stand for the partial derivatives with respect to the coordinates `ξ`. -/
  partialDeriv : σ → Derivation ℂ A A
  /-- The partial derivatives commute. -/
  partialDeriv_comm : Derivation.IsCommuting partialDeriv
  /-- The coordinates are invariant under the group. -/
  smul_ξ : ∀ (g : G) i, g • ξ i = ξ i
  /-- The group commutes with the partial derivatives. -/
  smul_partialDeriv : ∀ (g : G) i a, g • partialDeriv i a = partialDeriv i (g • a)
  /-- The restriction to the patch, that is, the composition with the map. -/
  ev : A →ₐ[ℂ] M
  /-- The evaluation at a point of the patch. -/
  point : M →ₐ[ℂ] ℂ
  /-- Taylor's theorem on the covering space, at the image of the point. -/
  taylor : Derivation.IsTaylorPoint partialDeriv (point.comp ev)
  /-- Taylor's theorem on the patch, for the derivations that obey the chain rule for the
  restriction. -/
  taylor_ev : Derivation.IsTaylorPoint (fun δ : Derivation.lifts partialDeriv ev ↦ δ.1) point
  /-- The projection of the patch is Zariski dense in the base. -/
  algebraicIndependent : AlgebraicIndependent ℂ (ev ∘ ξ)
  /-- Siegel's theorem: the field of invariant quotients of functions has a transcendence degree at
  most the dimension of the base. -/
  siegel : Algebra.trdeg ℂ
    (FixedPoints.intermediateField G : IntermediateField ℂ (FractionRing A)) ≤ #σ

/-- The matrix `C` of functions on a covering space is a projection whose kernel is the same at all
points of an orbit, and `τ γ` takes its image at `x` to its image at `γ x`. For an equivariant map
to a Grassmannian whose values have a common complement, the projections along this complement are
an example. -/
structure IsEquivariantProjection (τ : G →* Matrix n n ℂ) (C : Matrix n n A) : Prop where
  /-- The matrix `C` has the same kernel as its translates. -/
  kernel : ∀ γ : G, C * γ • C = C
  /-- The monodromy takes the image of a translate into that of `C`. -/
  image : ∀ γ : G, C * (const A (τ γ) * γ • C) = const A (τ γ) * γ • C

/-- Let `C` be an equivariant projection, and let `c` be the developing matrix `γ ↦ τ γ⁻¹`. There is
a matrix `P` of rational functions on the group with entries in the ring `translates` that is a
projection onto the image of `Y = c C`: it fixes this image, and its own image lies in it. In the
proof the value of `P` at `γ` is `γ • C`, so that the translates of `C` are rational in the
monodromy. -/
theorem IsEquivariantProjection.exists_translates_mul_eq [SMulCommClass G ℂ A]
    {C : Matrix n n A} (hC : IsEquivariantProjection τ C) :
    let Y := (developingMatrix A τ).1 * C.map (algebraMap A (RationalFunction A τ))
    ∃ P V, P * Y = Y ∧ Y * V = P ∧ ∀ i j, P i j ∈ translates A τ := by
  -- At `γ` the matrix `X = 1 - C + c C` has the inverse `U γ`, and `c C U` is the translate
  -- `γ • C`.
  intro Y
  let X := 1 - C.map (algebraMap ..) + Y
  let t := (const A).toMonoidHom.comp τ
  let U (γ : G) := 1 - γ • C + t γ * γ • C
  have C_mul (γ) : C * U γ = t γ * γ • C := by
    rw [mul_add, mul_one_sub, hC.kernel, sub_self, zero_add]
    exact hC.image γ
  have Y_mul (γ) : Y.map (value γ) * U γ = γ • C :=
    calc _ = t γ⁻¹ * C * U γ := by
          rw [Matrix.map_mul]
          rfl
      _ = γ • C := by
          rw [mul_assoc, C_mul, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have inverse (γ) : X.map (value γ) * U γ = 1 :=
    calc _ = (1 - C + Y.map (value γ)) * U γ := by
          rw [← (value γ).mapMatrix_apply, map_add, map_sub, map_one]
          rfl
      _ = U γ - t γ * γ • C + γ • C := by rw [add_mul, one_sub_mul, C_mul, Y_mul]
      _ = 1 := by rw [add_sub_cancel_right, sub_add_cancel]
  -- So `X` is invertible, and `P = c C X⁻¹` has the values `γ • C`.
  have unit : IsUnit X := isUnit_of_forall_value fun γ ↦ .of_mul_eq_one _ (inverse γ)
  obtain ⟨V, inv : V * X = 1⟩ := unit.exists_left_inv
  let P := Y * V
  have hP : P * X = Y := by rw [mul_assoc Y, inv, mul_one]
  have value_eq (γ : G) : P.map (value γ) = γ • C :=
    calc _ = (P * X).map (value γ) * U γ := by
          rw [Matrix.map_mul (L := P), mul_assoc, inverse, mul_one]
      _ = γ • C := hP ▸ Y_mul γ
  have entry (i j γ) : value γ (P i j) = γ • C i j := congr($(value_eq γ) i j)
  refine ⟨P, V, ?_, rfl, by simp [mem_translates, entry]⟩
  -- As `C` is idempotent, `Y C = Y` and `X C = Y`, so `P Y = P X C = Y C = Y`.
  have idem : C * C = C := by simpa using hC.kernel 1
  have Y_mul_C : Y * C.map (algebraMap ..) = Y := by rw [mul_assoc, ← Matrix.map_mul, idem]
  have X_mul_C : X * C.map (algebraMap ..) = Y := by
    rw [add_mul, one_sub_mul, ← Matrix.map_mul, idem, sub_self, zero_add, Y_mul_C]
  calc P * Y = P * X * C.map (algebraMap ..) := by rw [mul_assoc P, X_mul_C]
    _ = Y := by rw [hP, Y_mul_C]

namespace DensePatch

variable [IsDomain A] [SMulCommClass G ℂ A] (𝒞 : DensePatch G A M σ)

variable (τ) in
/-- The restriction of a function `a` to the orbit of the patch, the union of its images under the
group. It takes `γ ↦ γ • a` to `γ ↦ ev (γ • a)`, whose value at `γ` is `a` on the image under
`γ⁻¹`. -/
def restrictOrbit : translates A τ →ₐ[ℂ] RationalFunction M τ :=
  (map τ 𝒞.ev).comp (translates A τ).val

variable (τ) in
/-- The partial derivative `∂ / ∂ξ_i` as a derivation of the ring `translates`, which it preserves
because it commutes with the group. -/
def rationalDeriv (i : σ) : Derivation ℂ (translates A τ) (translates A τ) :=
  (derivation τ (𝒞.partialDeriv i)).restrictSubalgebra _ fun _ hφ ↦ mem_translates.2 fun γ ↦
    (congrArg _ (mem_translates.1 hφ γ)).trans (𝒞.smul_partialDeriv γ i _).symm

/-! ### The orbit is dense -/

open Algebra

include 𝒞 in
/-- The ring `translates` of the families `γ ↦ γ • a` that are rational in `τ γ` has over `ℂ` a
transcendence degree at most that of its members over `A` plus the number of coordinates.
Geometrically this is the dimension of a generic orbit plus that of the base. -/
theorem trdeg_le_add : trdeg ℂ (translates A τ) ≤
    trdeg A (adjoin A (range (translates A τ).val)) + #σ := by
  -- Embed the ring by `π` in the field `K` of fractions, and let `k` be the field of invariants.
  -- The ring that the image generates over `k` has a transcendence basis `Y` in the image.
  let K := FractionRing A
  let k : IntermediateField ℂ K := FixedPoints.intermediateField G
  let π := (IsScalarTower.toAlgHom ℂ A K).comp ((value 1).comp (translates A τ).val)
  obtain ⟨Y, free, card⟩ := exists_algebraicIndependent_mk_eq_trdeg k π
  -- By Artin's lemma the members of `Y` are independent over `A`.
  set B := adjoin A (range (translates A τ).val)
  have artin : AlgebraicIndependent A fun y : Y ↦ (⟨_, subset_adjoin ⟨y, rfl⟩⟩ : B) :=
    .of_comp B.val (algebraicIndependent_translates free)
  -- By Siegel's theorem `k` has a transcendence degree at most `#σ`.
  calc trdeg ℂ (translates A τ) ≤ trdeg k (adjoin k (range π)) + trdeg ℂ k :=
        AlgHom.trdeg_le_trdeg_adjoin_add k ((IsFractionRing.injective A K).comp value_one_injective)
    _ ≤ trdeg A B + #σ := by grw [← card, artin.cardinalMk_le_trdeg, 𝒞.siegel]

/-- Independence of matrix entries extends from the patch to the covering space, by Taylor's
theorem. For a function `a` on the covering space whose translates are rational in `τ`, let
`â : G → A` be `γ ↦ γ • a`. If some entries of `τ` are algebraically independent over the ring
generated over `M` by the restrictions of the `â` to the patch (`restrictOrbit`), they are so over
the ring generated over `A` by the `â`. -/
theorem algebraicIndependent_entry_of_restrict {ι : Type} {k : ι → n × n}
    (free : AlgebraicIndependent (adjoin M (range (𝒞.restrictOrbit τ))) (genericEntry M τ ∘ k)) :
    AlgebraicIndependent (adjoin A (range (translates A τ).val)) (genericEntry A τ ∘ k) := by
  -- The second ring `B` restricts to the first ring `S` and is closed under the derivatives `D i`.
  set S := adjoin M (range (𝒞.restrictOrbit τ))
  set B := adjoin A (range (translates A τ).val)
  let D (i) := derivation τ (𝒞.partialDeriv i)
  have restricts (φ : B) : map τ 𝒞.ev φ ∈ S :=
    (map τ 𝒞.ev).toRingHom.apply_mem_of_mem_adjoin φ.2 (fun a ↦ S.algebraMap_mem (𝒞.ev a))
      (forall_mem_range.2 fun a ↦ subset_adjoin ⟨a, rfl⟩)
  have closed (i) (φ : B) : D i φ ∈ B :=
    (D i).apply_mem_of_smul_mem φ.2 (fun _ hψ _ ↦ mul_mem hψ)
      (forall_mem_range.2 fun a ↦ subset_adjoin ⟨𝒞.rationalDeriv τ i a, rfl⟩)
      fun a ↦ B.algebraMap_mem (𝒞.partialDeriv i a)
  let restrict (φ : B) : S := ⟨_, restricts φ⟩
  let deriv (i) (φ : B) : B := ⟨_, closed i φ⟩
  -- Consider the linear relations `c` over `B` among monomials in the entries, which are complex
  -- functions. Apply Taylor's theorem to the values at `γ` of their `m`-th coefficients.
  rw [Monodromy.algebraicIndependent_iff] at free ⊢
  intro s b relation m hm
  ext γ
  let relations := {c : _ → B | ∀ γ,
    ∑ m ∈ s, (m.prod fun i e ↦ τ γ⁻¹ (k i).1 (k i).2 ^ e) • value γ (c m).1 = 0}
  refine 𝒞.taylor ((fun c ↦ value γ (c m).1) '' relations) ?_ _ ⟨b, relation, rfl⟩
  rintro _ ⟨c, hc, rfl⟩
  -- The restriction of a relation is a relation over `S`, so it is trivial.
  have restricted : restrict (c m) = 0 := free s (restrict ∘ c) (fun γ ↦ by
    simpa only [map_sum, map_smul, map_zero] using! congrArg 𝒞.ev (hc γ)) m hm
  have zero : 𝒞.ev (value γ (c m).1) = 0 := congr(value γ ($restricted).1)
  -- The derivative of a relation is a relation.
  have derived (i) : deriv i ∘ c ∈ relations := fun γ ↦ by
    simpa only [map_sum, Derivation.map_smul, map_zero] using! congrArg (𝒞.partialDeriv i) (hc γ)
  exact ⟨by simp [zero], fun i ↦ ⟨_, derived i, rfl⟩⟩

variable [HasIrreducibleClosure τ] [IsDomain M]

/-- Restriction to the orbit of the patch does not lower the transcendence degree: that of the
families `γ ↦ γ • a` in `translates` over `A` is at most that of their restrictions to the patch
over `M`. Geometrically these are the dimensions of a generic orbit and of the orbit of the
patch. -/
theorem trdeg_translates_le : trdeg A (adjoin A (range (translates A τ).val)) ≤
    trdeg M (adjoin M (range (𝒞.restrictOrbit τ))) := by
  -- The dimension of an orbit is that of the group, `#E`, less that of the stabiliser, which is
  -- `#E'` for the patch. So add `#E'` to both sides, and use the tower law twice.
  set S := adjoin M (range (𝒞.restrictOrbit τ))
  set B := adjoin A (range (translates A τ).val)
  obtain ⟨E, basis⟩ := exists_isTranscendenceBasis_genericEntry A τ A
  obtain ⟨E', basis'⟩ := exists_isTranscendenceBasis_genericEntry M τ S
  rw [← Cardinal.add_le_add_iff_of_lt_aleph0 (Cardinal.lt_aleph0_of_finite E')]
  calc trdeg A B + #E' ≤ trdeg A B + trdeg B (RationalFunction A τ) := by
        -- By Taylor's theorem the entries `E'` stay independent over `B`.
        grw [(𝒞.algebraicIndependent_entry_of_restrict basis'.1).cardinalMk_le_trdeg]
    _ = #E := by rw [trdeg_add_eq, basis.cardinalMk_eq_trdeg]
    _ ≤ trdeg M (RationalFunction M τ) :=
        -- The entries `E` stay independent over `M`.
        (algebraicIndependent_of_nontrivial basis.1).cardinalMk_le_trdeg
    _ = trdeg M S + #E' := by rw [basis'.cardinalMk_eq_trdeg, trdeg_add_eq]

/-- **The orbit of the patch is dense**: the restriction to the orbit is injective. That is, let the
translate `γ • a` of a function `a` on the covering space be a rational function of the matrix `τ γ`
(`translates`). If `a` vanishes on all translates of the patch, the image of the holomorphic map
that `𝒞` describes, then it is zero. Here the Zariski closure of `τ G` is irreducible and `M` is a
domain. -/
theorem restrictOrbit_injective : Function.Injective (𝒞.restrictOrbit τ) := by
  -- The restrictions generate a ring `S` over `M`. Those of some set `X` of functions form a
  -- transcendence basis of `S`.
  let S := adjoin M (range (𝒞.restrictOrbit τ))
  obtain ⟨X, x_free, card : #X = trdeg M S⟩ :=
    exists_algebraicIndependent_mk_eq_trdeg M (𝒞.restrictOrbit τ)
  -- The set `X` is no larger than a finite transcendence basis `E`.
  obtain ⟨E, basis⟩ := exists_isTranscendenceBasis_genericEntry M τ M
  obtain ⟨e⟩ : #X ≤ #E := basis.cardinalMk_eq_trdeg ▸ x_free.cardinalMk_le_trdeg
  have : Finite X := .of_injective e e.injective
  have := Fintype.ofFinite X
  -- The coordinates are invariant, so their families of translates are constant. With their
  -- restrictions the `X` are independent members of the image, as many as the transcendence degree
  -- of the source allows.
  let ξ (i) : translates A τ := ⟨algebraMap A _ (𝒞.ξ i), mem_translates.2 (𝒞.smul_ξ · i |>.symm)⟩
  refine AlgHom.injective_of_algebraicIndependent _ (𝒞.algebraicIndependent.sumElim_comp x_free)
    (Sum.forall.2 ⟨(⟨·, rfl⟩), (⟨ξ ·, rfl⟩)⟩) ?_
  calc trdeg ℂ (translates A τ) ≤ trdeg M S + #σ := by
        grw [𝒞.trdeg_le_add, 𝒞.trdeg_translates_le]
    _ = Fintype.card (X ⊕ σ) := by simp [← card]

end DensePatch

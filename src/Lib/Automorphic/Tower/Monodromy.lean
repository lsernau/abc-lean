import Lib.Automorphic.Tower.Galois
import Lib.Complex.Multivalued.Galois
import Lib.Complex.Variety.Irreducible
import Lib.Field.Automorphism.GenericPoint
import Lib.Hermitian.PeriodMap.Rigidity

/-!
# Monodromy at generic points of the tower

This file proves an isogeny theorem: a point of a Shimura variety whose `l`-adic Galois
representation is conjugate to that of a generic point is a Hecke translate of it. Let `X` be a
hermitian symmetric domain with Lie algebra `𝔤`, and let `G = Aut 𝔤`. We write `G(ℚ)` for the
rational automorphisms that preserve `X`, outer ones included (`rationalGroup`); Hecke translates
are taken under this group. Let forms `θ` of weight `k` embed `Γ \ X` in projective space for a
principal congruence subgroup `Γ` of level divisible by `3`. The closure `𝒜` of `G(ℚ)` in `G(𝔸_f)`
acts on the ring `R` of cusp forms over `ℚ̄` of all levels and constants (`formRing`). A point
`w = (y, s)` of the *cone* `X × ℂˣ` gives `ev_w : R → ℂ`, which is `f ↦ f(y) s ^ j` in weight `k j`;
it is *generic* if `ev_w` is injective.

Main result (`exists_ratAct_eq_of_semiconj`): let the datum be faithful (`IsFaithful`), `w` generic
and `w'` any point of the cone. Consider the pairs `(a, a')` in `𝒜` with `a ≡ 1` modulo the level of
`Γ`, `ρ ev_w = ev_w a` and `ρ ev_w' = ev_w' a'` for some `ρ ∈ Aut ℂ`. If one automorphism of
`𝔤 ⊗ ℚ_l` conjugates each `a` to `a'`, then `w'` lies over `α y` for some `α ∈ G(ℚ)`.

Idea: `(θ(w), θ(w'))` is a generic point of a variety over `ℚ̄` with two maps to `Γ \ X`. The
monodromy along a loop is such a pair (`exists_periodMap_of_generic`). So the lifts of the two maps
to `X` have conjugate monodromy and differ by an element of `G(ℚ)` (`PeriodMap.Rigidity`, from the
theorem of the fixed part). This is a step of `Tower.Conjugation`.

Reference: Deligne, Théorie de Hodge II, 1971, 4.1.2; Milne, Shimura varieties and moduli, 2011, §6.
-/

open FiniteAdele Function Matrix Set

/-- Let `B` be the universal cover of an affine variety with countable ring `A`, finite étale over
the complement of a hypersurface in affine space (`Cover`), let `y` lie over a generic point, and
let `δ` be a deck transformation. One automorphism of `ℂ` takes `g (δ • y)` to `g y` for all
holomorphic functions `g` on the cover that are integral over `A`. -/
theorem ComplexPoint.Cover.exists_ringEquiv_apply_eq {k A σ : Type} [Field k] [Algebra k ℂ]
    [CommRing A] [IsDomain A] [Algebra k A] [Countable A] [Fintype σ] {z : σ → A} {Δ}
    (B : Cover (k := k) z Δ) {y} (generic : Injective (B y)) (δ : B.group) :
    ∃ ρ : ℂ ≃+* ℂ, ∀ g : B.p.holomorphic, IsIntegral A g → ρ (g.1 (δ • y)) = g.1 y := by
  -- Both evaluations are injective on `A`, hence on its integral closure `S`, which is countable.
  have : FaithfulSMul A B.p.holomorphic := (faithfulSMul_iff_algebraMap_injective ..).2
    fun _ _ same ↦ generic congr(($same).1 y)
  let S := integralClosure A B.p.holomorphic
  have : Countable S := (Algebraic.countable A _).mono fun _ hg ↦ IsIntegral.isAlgebraic hg
  have injective {x} (generic : Injective (B x)) :
      Injective ((B.p.holomorphic.eval x).toRingHom.comp S.val.toRingHom) :=
    (RingHom.injective_iff_ker_eq_bot _).2 <|
      Ideal.eq_bot_of_under_eq_bot (R := A) ((RingHom.injective_iff_ker_eq_bot (B x)).1 generic)
  obtain ⟨ρ, eq⟩ := Complex.exists_ringEquiv_apply_eq_of_injective
    (injective (x := δ • y) (by rwa [B.apply_smul])) (injective generic)
  exact ⟨ρ, fun g hg ↦ eq ⟨g, hg⟩⟩

noncomputable section

namespace HermitianDatum.CongruenceTower

open Model

variable {n k M : ℕ} {D : HermitianDatum n} {P : D.Model} [hP : P.IsPrincipal k M]

local notation "ev" => evalForm (D := D) (k := k)
local notation "θ" => Model.coord P
local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- **Pull-back of forms.** Let `f` be a holomorphic map from a Riemann domain (a space with a local
homeomorphism to `ℂ^σ`) to the hermitian symmetric domain. Let `v` be holomorphic functions such
that `v(y)` is proportional to `θ(f y)`, and let `v i` have no zeros. There is a ring homomorphism
`φ` from the forms to the holomorphic functions that takes `θ` to `v`, such that the value of `φ F`
at `y` is that of `F` at the point `w` of the cone over `f y` with `θ_i(w) = v_i(y)`. -/
theorem exists_ringHom_pullback {Y σ : Type} [TopologicalSpace Y] [Fintype σ]
    {p : RiemannDomain Y (σ → ℂ)} {f : Y → D.domain}
    (hf : ∀ y, D.IsHolomorphicMap (f <| p.sheet y ·) (p.sheet y).source) {v : P.κ → p.holomorphic}
    {i} (ne : ∀ y, (v i).1 y ≠ 0) (above : ∀ y, Proportional (P.θ (f y)) (v · |>.1 y)) :
    ∃ φ : D.formRing k →+* p.holomorphic, (∀ a, φ (θ a) = v a) ∧
      ∀ y w, w.1 = f y → ev w (θ i) = (v i).1 y → ∀ F, (φ F).1 y = ev w F := by
  -- Write `v = s θ(f)`, and let `W = (f, s)` be the map to the cone.
  choose s s_ne eq using above
  let W (y) : D.domain × ℂˣ := (f y, .mk0 _ (s_ne y))
  have coords (a y) : ev (W y) (θ a) = (v a).1 y :=
    (evalForm_coord ..).trans (congrFun (eq y) a).symm
  have θ_ne (y) : P.θ (f y) i ≠ 0 := right_ne_zero_of_mul (congrFun (eq y) i ▸ ne y)
  -- The values at `(f, 1)` are holomorphic, and so is the quotient `s = v i / θ_i(f)`.
  have pull (F) : (fun y ↦ ev (f y, 1) F) ∈ p.holomorphic := by
    obtain ⟨g, hg, values⟩ := exists_isHolomorphic_apply_eq (formToHolomorphic F)
    simpa [comp_def, ← values, formToHolomorphic_apply] using!
      hg.holomorphic_comp (g := (f · |>.1)) hf
  have scale : s ∈ p.holomorphic := by
    simpa [← coords, evalForm_coord, W, θ_ne] using!
      (v i).2.mul ((pull (θ i)).inv (by simp [evalForm_coord, θ_ne]))
  -- So the values at `W` of forms of degree `j`, which differ by `s ^ j`, are holomorphic.
  have holomorphic : ∀ F, RingHom.pi (ev <| W ·) F ∈ p.holomorphic.toSubring :=
    apply_mem_of_isHomogeneous fun j F hF ↦ mem_of_eq_of_mem
      (funext fun y ↦ hF.evalForm_eq (f y) (W y).2) (mul_mem (pow_mem scale j) (pull F))
  refine ⟨.codRestrict _ _ holomorphic, fun a ↦ Subtype.ext (funext (coords a)),
    fun y w point value ↦ ?_⟩
  -- A point of the cone is determined by its point of the domain and one coordinate.
  have same : w.2 * P.θ (f y) i = s y * P.θ (f y) i := by
    simpa only [← coords, evalForm_coord, point] using! value
  obtain rfl : w = W y := Prod.ext point (Units.ext (mul_right_cancel₀ (θ_ne y) same))
  exact fun _ ↦ rfl

-- The image of an element of the group `Γ` of the model in the adelic closure `𝒜` of `G(ℚ)`.
local notation "ι" γ:max => D.toAdelicClosure (autToRational (Subtype.val γ))

/-- The pairs `(a, a')` in the closure `𝒜` of `G(ℚ)` in `G(𝔸_f)` such that one automorphism `ρ` of
`ℂ` translates the complex point `χ` of the ring of forms by `a` and `ξ` by `a'`: `ρ χ = χ a` and
`ρ ξ = ξ a'`, written `a ~ a'`. It imitates the image of the product of the Galois representations
attached to two points of a Shimura variety, and serves to compare them. -/
def jointTranslations (χ ξ : D.formRing k →+* ℂ) :
    Subgroup (D.adelicClosure × D.adelicClosure) where
  carrier := {q | ∃ ρ : ℂ ≃+* ℂ, (∀ F, ρ (χ F) = χ (q.1 • F)) ∧ ∀ F, ρ (ξ F) = ξ (q.2 • F)}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := fun ⟨ρ, h⟩ ⟨ρ', h'⟩ ↦ ⟨ρ * ρ', by simp [h, h', mul_smul]⟩
  inv_mem' := fun ⟨ρ, h⟩ ↦ ⟨ρ.symm, by simp [ρ.symm_apply_eq, h]⟩

/-- **A period map through a generic point.** Let `B` be the universal cover of an affine variety
over `ℚ̄` with ring `A`, finite étale over the complement of a hypersurface in affine space
(`Cover`), and let `y` lie over a generic point. Let `θ` be the forms that embed `Γ \ X`, for `Γ`
principal of level divisible by `3`, and let elements `v` of `A` take at `y` the values of `θ` at a
point `w` of the cone `X × ℂˣ`, where the first coordinate `v (J 0)` of a chart `J` is a unit. Then
the map to `Γ \ X` given by `v` lifts to a holomorphic map `f : B → X`, with a monodromy `ρ`, that
takes `y` to the point under `w`. The monodromy is induced by automorphisms of `ℂ`: if `τ` takes the
values at `δ • y` of the functions that are integral over `A` to their values at `y`, then it takes
the value at `w` of each form `F` of any level to that of `ι (ρ δ) • F`, where `ι` maps `Γ` to the
adelic closure of `G(ℚ)`. -/
theorem exists_periodMap_of_generic {A σ : Type} [CommRing A] [Algebra ℚ̄ A] [Fintype σ]
    {z : σ → A} {Δ} (B : ComplexPoint.Cover (k := ℚ̄) z Δ) {v : P.κ → A} (J : P.Atlas k)
    (unit : IsUnit (v (J 0))) {y : B.Y} {w : D.domain × ℂˣ} (generic : Injective (B y))
    (values : ev w ∘ θ = B y ∘ v) :
    ∃ (f : B.Y → D.domain) (ρ : B.group →* P.Γ),
      f y = w.1 ∧
      (∀ δ x, f (δ • x) = ρ δ • f x) ∧
      (∀ x, D.IsHolomorphicMap (f <| B.p.sheet x ·) (B.p.sheet x).source) ∧
      (∀ x, Proportional (P.θ (f x)) (B x ∘ v)) ∧
      ∀ δ (τ : ℂ ≃+* ℂ), (∀ g : B.p.holomorphic, IsIntegral A g → τ (g.1 (δ • y)) = g.1 y) →
        ∀ F, τ (ev w F) = ev w (ι (ρ δ) • F) := by
  -- The `v` satisfy the relations of `θ` and lie in the chart, so they map the variety to the cone.
  have relations : SpecializesOver ℚ̄ θ v :=
    .trans (values ▸ .algHom_comp θ ⟨ev w, evalForm_algebraMap w⟩) (.of_injective _ (B y) generic)
  have cone (x : ComplexPoint ℚ̄ A) : x ∘ v ∈ P.cone :=
    have special : SpecializesOver ℚ̄ θ (x ∘ v) := relations.trans (.algHom_comp _ x)
    mem_cone_of_specializesOver special ⟨J, (unit.map x).ne_zero⟩
  -- Lift this map to the cover, through the given point at `y`.
  obtain ⟨f, ρ, through, moves, lifts, hf⟩ :=
    P.isLocalEmbedding.exists_equivariant_lift P.isUniformization B cone
      (values.subst (proportional_evalForm_coord w))
  refine ⟨f, ρ, through, moves, hf, lifts, fun δ τ sends F ↦ ?_⟩
  -- Pull the forms back by `φ`. Its values at `δ • y` are those at the translate `w'` of `w` by
  -- `ρ δ`, which has the same coordinates as `w`. The case `δ = 1` gives the values at `y`.
  let j := algebraMap A B.p.holomorphic
  obtain ⟨φ, coords, eq⟩ := exists_ringHom_pullback (k := k) (v := j ∘ v) hf
    (fun x ↦ (unit.map (B x)).ne_zero) lifts
  have value (δ F) : (φ (ι (ρ δ) • F)).1 (δ • y) = ev w F := by
    let w' := coneAct k (autToRational (ρ δ).1) w
    have moved (F) : ev w' (ι (ρ δ) • F) = ev w F := by simp [w', evalForm_coneAct]
    have first : ev w' (θ (J 0)) = (j (v (J 0))).1 (δ • y) := by
      rw [← hasLevel_coord (J 0) _ (hP.toAdelicClosure_mem_level (ρ δ).2)]
      simpa [j] using (moved _).trans (congrFun values _)
    exact (eq _ w' (by rw [moves, through]; rfl) first _).trans (moved F)
  -- Forms are integral over `ℚ[θ, 1 / θ₀]`, which `φ` maps to the image of `A`.
  obtain ⟨u, one⟩ := unit.exists_left_inv
  have image {a g} (eq : j a = g) : IsIntegral A g := eq ▸ isIntegral_algebraMap
  let : Algebra ℚ A := .compHom A (algebraMap ℚ ℚ̄)
  have integral : ∀ F, IsIntegral A (φ F) := isIntegral_map_of_mul_coord_eq_one J
    (fun a ↦ image (coords a).symm) (image (a := u) rfl) (by simpa [coords] using congrArg j one)
  calc τ (ev w F) = τ ((φ (ι (ρ δ) • F)).1 (δ • y)) := by rw [value]
    _ = (φ (ι (ρ δ) • F)).1 y := sends _ (integral _)
    _ = ev w (ι (ρ δ) • F) := by simpa using value 1 _

/-- **The conjugates of a generic point are dense.** Let `θ` be the forms that embed `Γ \ X`, and
let no nonzero form vanish at the point `w` of the cone `X × ℂˣ`. Let `V ⊆ X` be the preimage of a
Zariski closed subset of `Γ \ X`. If each conjugate over `ℚ̄` of the vector `θ(w)` is proportional
to `θ(x)` for some `x ∈ V`, then `V = X`. -/
theorem domain_subset_of_forall_conjugate {w} (hw : Injective (ev w)) {V}
    (closed : P.toQuasiProjectiveModel.IsClosed V)
    (mem : ∀ τ : ℂ ≃ₐ[ℚ̄] ℂ, ∃ x ∈ V, Proportional (P.θ x) (τ ∘ ev w ∘ θ)) : D.domain ⊆ V := by
  -- An equation `F` of `V` vanishes at the conjugates of `θ(w)`, hence at each specialization
  -- of `θ(w)`. As `w` is generic, `θ(x)` is one.
  intro x hx
  refine closed.mem_of_proportional_of_mem_zeroLocus hx .rfl fun F hF ↦ ?_
  let e (w) : D.formRing k →ₐ[ℚ̄] ℂ := ⟨ev w, evalForm_algebraMap w⟩
  have special : SpecializesOver ℚ̄ (ev w ∘ θ) (ev (⟨x, hx⟩, 1) ∘ θ) :=
    .comp_of_injective θ (e w) hw (e _)
  simpa [comp_def, evalForm_coord] using
    special.aeval_eq_zero_of_forall_conjugate fun τ ↦ hF _ (mem τ)

variable (P) in
include hP in
/-- **The isogeny theorem at a generic point.** Let `Γ \ X` have a principal model of level `M`. Let
the datum be faithful, and let `w`, `w'` be points of the cone `X × ℂˣ` such that no nonzero form of
any level vanishes at `w`. Let their `l`-adic Galois representations be conjugate by an automorphism
`η` of `𝔤 ⊗ ℚ_l`: for each pair `(a, a')` in `jointTranslations` with `a ≡ 1` modulo `M`, it
conjugates the component at `l` of `a` to that of `a'`. Then `w'` is a Hecke translate of `w`: some
`α ∈ G(ℚ)` takes the point of `X` under `w` to that under `w'`. -/
theorem exists_ratAct_eq_of_semiconj (faithful : D.IsFaithful) {w w'} (hw : Injective (ev w))
    {l} [Fact l.Prime] {η} (aut : η ∈ D.autGroup ℚ_[l])
    (conj : ∀ p ∈ jointTranslations (ev w) (ev w'), p.1 ∈ D.adelicClosure.level M →
      η * localPart l p.1.1 = localPart l p.2.1 * η) :
    ∃ α : D.rationalGroup, α.1 • w.1.1 = w'.1 := by
  -- Both points come from one generic point of a variety `Z` that maps twice to the model. Lift the
  -- two maps to the domain. Their monodromy consists of joint translations, so `η` conjugates one
  -- monodromy to the other. By rigidity the two lifts differ by a rational automorphism.
  let z := ![w, w']
  -- Take for `Z` an étale model of the field `L` of the values `t` of `θ` at both points, on which
  -- the nonzero `t` are units. Its generic point `ε` is the inclusion of its ring in `ℂ`.
  let L := IntermediateField.adjoin ℚ̄ (range fun a : Fin 2 × P.κ ↦ ev (z a.1) (θ a.2))
  let t (a : Fin 2 × P.κ) : L := ⟨_, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩
  obtain ⟨s, basis⟩ := exists_finset_isTranscendenceBasis ℚ̄ L
  obtain ⟨Z, mem⟩ := EtaleModel.exists_of_isTranscendenceBasis basis (range t ∪ range t⁻¹)
  let v (i a) : Z.ring := ⟨t (i, a), mem (by simp)⟩
  -- Each point lies in a chart `J i`, whose first coordinate is then a unit.
  obtain ⟨J, ne⟩ : ∃ J : Fin 2 → P.Atlas k, ∀ i, ev (z i) (θ (J i 0)) ≠ 0 :=
    Classical.skolem.1 fun i ↦ exists_chart_evalForm (z i)
  have unit (i) : IsUnit (v i (J i 0)) := Submonoid.isUnit_iff_and.2
    ⟨Subtype.coe_ne_coe.1 (by simp [v, t, ne]), mem (.inr ⟨_, rfl⟩)⟩
  let ε := L.val.comp Z.ring.val
  -- Lift both maps to the universal cover `B` of `Z`, through the given points at some `y` over
  -- `ε`.
  obtain ⟨B⟩ := ComplexPoint.nonempty_cover Z.finiteEtale
  obtain ⟨y, above : B y = ε⟩ := B.surjective ε
  have hy : Injective (B y) := above ▸ L.val.injective.comp Subtype.val_injective
  choose f ρ through moves hf lifts translates using fun i ↦
    exists_periodMap_of_generic B (J i) (unit i) (w := z i) hy (above ▸ rfl)
  -- The lifts `f i` are holomorphic (`hf`) and have the monodromies `ρ i`.
  change ∀ i, f i y = (z i).1 at through
  change ∀ i δ x, f i (δ • x) = ρ i δ • f i x at moves
  change ∀ i x, Proportional (P.θ (f i x)) (B x ∘ v i) at lifts
  -- The points `δ • y` and `y` both lie over `ε`, so an automorphism `τ δ` of `ℂ` matches the
  -- values there of the functions that are integral over the countable ring of `Z`.
  have := Algebra.EssFiniteType.countable ℚ̄ L
  choose τ sends using B.exists_ringEquiv_apply_eq hy
  -- It translates the point `z i` by `ρ i δ`.
  replace translates (i δ) : ∀ F, τ δ (ev (z i) F) = ev (z i) (ι (ρ i δ) • F) :=
    translates i δ _ (sends δ)
  -- So the two monodromies form a joint translation, and `η` conjugates one to the other.
  have joint (δ) : (ι (ρ 0 δ), ι (ρ 1 δ)) ∈ jointTranslations (ev w) (ev w') :=
    ⟨τ δ, translates 0 δ, translates 1 δ⟩
  have monodromy (δ) : η.1 * (ρ 0 δ).1.1.1.map (↑) = (ρ 1 δ).1.1.1.map (↑) * η.1 := by
    simpa only [← map_intCast_map_ratCast (K := ℚ_[l])] using!
      congrArg Units.val (conj _ (joint δ) (hP.toAdelicClosure_mem_level (ρ 0 δ).2))
  -- The first lift is Zariski dense, as it reaches the conjugates of the generic point `w`. So its
  -- image, a dense branch in the slice `X` of `𝔤`, has the direction `𝔤`. By rigidity a rational
  -- `α` takes it to the second lift.
  have dense (V) (closed : P.toQuasiProjectiveModel.IsClosed V) (mem : range (f 0 · |>.1) ⊆ V) :
      D.domain ⊆ V := domain_subset_of_forall_conjugate hw closed fun τ ↦ by
    obtain ⟨x, eq : B x = τ.toAlgHom.comp ε⟩ := B.surjective _
    have reaches : Proportional (P.θ (f 0 x)) (τ ∘ ev w ∘ θ) := by simpa [eq] using! lifts 0 x
    exact ⟨f 0 x, mem ⟨x, rfl⟩, reaches⟩
  have full : rationalDirection (range (f 0 · |>.1)) = ⊤ :=
    (isBranch_range (hf 0) (moves 0)).rationalDirection_eq ⟨y, rfl⟩
      (faithful.isSliceDirection_top (f 0 y).2) (by simp [slice_top, range_subset_iff])
      (by simpa only [slice_top] using dense)
  obtain ⟨α, eq⟩ : ∃ α : D.rationalGroup, ∀ x, α.1 • (f 0 x).1 = (f 1 x).1 :=
    exists_ratAct_eq_of_monodromy (ρ := fun i ↦ P.Γ.subtype.comp (ρ i)) ⟨η.isUnit, aut⟩ hf moves
      monodromy full
  exact ⟨α, by simpa only [through] using! eq y⟩

end HermitianDatum.CongruenceTower


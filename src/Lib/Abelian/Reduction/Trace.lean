import Lib.Abelian.Height.Form
import Lib.Abelian.Reduction.CongruentEmbedding
import Lib.NumberField.Discriminant.Different

/-!
# A bound for a top form at a prime, by adding up conjugate points

This file bounds the denominator, at a prime, of the value of an invariant top form of an abelian
variety `A` on the derivatives of a point. The comparison of Faltings and theta heights
(`Lib.Theta.HeightComparison.IsogenyMatrix`) uses this.

Let `A` be defined over `K`, let `K ⊆ M` and `k` be number fields, and let the invariant top form
`ω` be regular on all valuation rings essentially smooth over `𝓞 M`. Let `v` be a prime
of `L = M k`. The *logarithmic derivative* (`logDeriv`) of a point of `A(F)` along a derivation is
its derivative, translated to the origin. Let `dim A` derivations of `F / L` be integral on a model
at `v` with `N` coordinates and equations of degree at most `d` (`IsIntegralModel`), and let a point
have logarithmic derivatives defined over `L`. Then the value of `ω` on these logarithmic
derivatives, times `(disc k · n!) ^ dim A` with `n = d ^ N`, is integral at `v`
(`valuation_mul_det_le_one`).

Deform parameters on the special fibre of the model by generic multiples of monomials times the
members of an integral basis of `k`, as in Weil's restriction of scalars. This gives a transcendence
basis `X`. Add up in `A` the conjugates of the point under inertia over `M(X)`. Inertia fixes the
sum, so it induces a smooth valuation ring, where `ω` is regular. Along some derivation that is
integral on `X`, all conjugates that fix `k` have the same logarithmic derivative, and that of the
others is zero.

Reference: a step towards Pazuki, *Theta height and Faltings height*, 2012, Thm 1.1 and Cor. 1.3;
for Chai's base change conductor, Pazuki, *Heights, ranks and regulators of abelian varieties*,
2016, Def. 3.3.
-/

open IntermediateField Matrix MulAction NumberField FunctionField
open scoped NNReal Nat

variable {K M L F Ω : Type} [Field K] [Field M] [Field L] [Field F] [Field Ω]

/-! ### Conjugates of a function field -/

namespace FunctionField

open IsLocalRing Module Set
open Submodule (span mem_span_range_iff_exists_fun)

variable [Algebra M F]

/-- The automorphisms of `Ω / N` act on the embeddings of `F` in `Ω` by composition. -/
scoped instance [Algebra M Ω] {N : Type} [Field N] [Algebra M N] [Algebra N Ω]
    [IsScalarTower M N Ω] : MulAction Gal(Ω/N) (F →ₐ[M] Ω) where
  smul τ := (τ.restrictScalars M).toAlgHom.comp
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- **The conjugates of a finitely generated field.** Let `Ω` be algebraic over `N`, and `G` a group
of automorphisms of `Ω / N`. An embedding `ε` of `F` has finitely many conjugates under `G`. -/
theorem finite_orbit_algHom [Algebra.EssFiniteType M F] [Algebra M Ω]
    {N : IntermediateField M Ω} [Algebra.IsAlgebraic N Ω] (G : Subgroup Gal(Ω/N)) (ε : F →ₐ[M] Ω) :
    (orbit G ε).Finite := by
  -- What fixes the images of generators fixes `ε`, and these images have finite orbits.
  let x (a : Algebra.EssFiniteType.finset M F) := ε a
  have le : stabilizer G x ≤ stabilizer G ε := fun _ fixes ↦
    Algebra.EssFiniteType.algHom_ext Ω _ _ fun a ha ↦ congrFun fixes ⟨a, ha⟩
  exact finite_orbit_of_stabilizer_le le <|
    finite_orbit_pi fun _ ↦ (Algebra.IsAlgebraic.isAlgebraic (R := N) _).finite_orbit G

/-- **One integral derivation that extends derivations along several embeddings.** Let `M` have
characteristic zero. Let the `ρ p` (`p : α`) embed `F` in a field `Ω` with a valuation ring `O`.
Parameters `t i` (`i : ι`) in `F` are deformed by terms `f w` (`w : Ψ`) in `F` with coefficients
`U (w, i)` in `Ω`, algebraically independent over each image (`free`). The deformed parameters
`H i = ρ p (t i) + ∑ U (w, i) · ρ p (f w)` are the same for all `p` (`equations`), and `U`, `H` form
a transcendence basis of `Ω / M`. Differentiate `H i` along a derivation `D p` of `F`, for constant
`U`. Let the result, a function of `p`, be an integral combination of the functions
`p ↦ ρ p (f w)` (`derivative_mem`). Then some derivation `δ` is integral on the basis and has
`δ ∘ ρ p = ρ p ∘ D p` for all `p`. -/
theorem exists_derivation_extends_of_mem_span [CharZero M] [Algebra M Ω] {ι Ψ α : Type}
    [Fintype Ψ] {O : ValuationSubring Ω} {ρ : α → F →ₐ[M] Ω} {D : α → Derivation M F F}
    {t : ι → F} {f : Ψ → F} {U : Ψ × ι → Ω} {H : ι → Ω}
    (free : ∀ p, AlgebraicIndependent (ρ p).range U)
    (basis : IsTranscendenceBasis M (Sum.elim U H))
    (equations : ∀ p i, ρ p (t i) + ∑ w, U (w, i) * ρ p (f w) = H i)
    (derivative_mem : ∀ i, (fun p ↦ ρ p (D p (t i)) + ∑ w, U (w, i) * ρ p (D p (f w))) ∈
      span O (range fun w p ↦ ρ p (f w))) :
    ∃ δ : Derivation M Ω Ω, (∀ q, δ (Sum.elim U H q) ∈ O) ∧ ∀ p r, δ (ρ p r) = ρ p (D p r) := by
  -- Let `δ` kill `H` and take `U` to minus the coefficients `c` of the combinations.
  have := Algebra.charZero_of_charZero M F
  choose c combination using fun i ↦ (mem_span_range_iff_exists_fun _).1 (derivative_mem i)
  obtain ⟨δ, hδ⟩ := Derivation.exists_apply_eq_of_algebraicIndependent basis.1
    (Sum.elim (fun (w, i) ↦ -c i w) 0)
  refine ⟨δ, by simp [hδ], fun p r ↦ ?_⟩
  -- Extend `D p` along `ρ p` to a derivation `δ'` with the same values on `U`.
  algebraize [(ρ p).toRingHom]
  have independent : AlgebraicIndependent F U :=
    .of_ringHom_of_comp_eq (ρ p).rangeRestrict (RingHom.id Ω) (free p) (RingHom.injective _) rfl
  obtain ⟨δ', on_F : ∀ r, δ' (ρ p r) = ρ p (D p r), on_U⟩ :=
    (D p).exists_extends independent fun (w, i) ↦ -c i w
  -- It kills `H`, by the Leibniz rule. So it agrees with `δ` on the transcendence basis.
  have on_H (i) := calc δ' (H i)
    _ = ρ p (D p (t i)) + ∑ w, U (w, i) * ρ p (D p (f w)) - ∑ w, c i w * ρ p (f w) := by
      simp [← equations p, on_F, on_U, Finset.sum_add_distrib, mul_comm (ρ p _), add_assoc,
        sub_eq_add_neg]
    _ = 0 := by simp [← congrFun (combination i) p, Algebra.smul_def]
  have same : δ = δ' := derivation_ext basis (by simp [hδ, on_U, on_H])
  rw [same, on_F]

/-- **The discriminant singles out one embedding of a number field.** Let `B` be the integral basis
of `k`, and let the `e p` and `e₀` embed `k` in an algebraically closed field with a valuation ring.
If `g` is an integral combination of the functions `ω v` where `e p = e₀`, then `disc k · g`, cut
off to zero where `e p ≠ e₀`, is an integral combination of the functions `e (B m) · ω v`
everywhere. -/
theorem ite_discr_mul_mem_span [CharZero Ω] [IsAlgClosed Ω] {k V α : Type} [Field k] [NumberField k]
    [DecidableEq (k →+* Ω)] [Fintype V] {O : ValuationSubring Ω} (e : α → k →+* Ω) (e₀ : k →+* Ω)
    (g : α → Ω) (ω : V → α → Ω) (mem : (fun p : {p // e p = e₀} ↦ g p) ∈
      span O (range fun v (p : {p // e p = e₀}) ↦ ω v p)) :
    (fun p ↦ if e p = e₀ then discr k * g p else 0) ∈
      span O (range fun (w : _ × V) p ↦ e p (RingOfIntegers.basis k w.1) * ω w.2 p) := by
  -- Let `β` be the dual basis; `disc k · β` is integral. The coefficients are `disc k · β m · c v`.
  let B := RingOfIntegers.basis k
  obtain ⟨β, β_mem, dual⟩ := exists_mem_inverseDifferent_sum_mul_eq_ite k Ω
  obtain ⟨c, combination⟩ := (mem_span_range_iff_exists_fun _).1 mem
  have integral (m) : e₀ (discr k * β m) ∈ O :=
    O.map_mem_of_isIntegral e₀ (by simp) (isIntegral_discr_mul (β_mem m))
  refine (mem_span_range_iff_exists_fun _).2 ⟨fun w ↦ ⟨_, integral w.1⟩ * c w.2, funext fun p ↦ ?_⟩
  calc _ = discr k * ((∑ m, e p (B m) * e₀ (β m)) * ∑ v, c v * ω v p) := by
        rw [Finset.sum_mul_sum]
        simp [B, Finset.mul_sum, Fintype.sum_prod_type, Algebra.smul_def, mul_assoc, mul_left_comm]
    _ = _ := by
        rw [dual]
        split_ifs with same
        · simp [← congrFun combination ⟨p, same⟩, Algebra.smul_def]
        · simp

/-- **Counting embeddings.** Let `y` generate `F / L` and lie in the monoid `S`, and let the `σ p`
be distinct embeddings of `F` over `L`. If for each member of `S` the tuple of its images is a
combination of the tuples `ω v`, then the embeddings are at most as many as the `ω v`. -/
theorem card_algHom_le_of_mem_span [Algebra L F] [Algebra L Ω] {N V α : Type} [Fintype V]
    [Fintype α] {y : N → F} (top : adjoin L (range y) = ⊤) {S : Submonoid F} (y_mem : ∀ c, y c ∈ S)
    {σ : α → F →ₐ[L] Ω} (distinct : σ.Injective) {ω : V → α → Ω}
    (mem : ∀ x : S, (σ · x) ∈ span Ω (range ω)) : Fintype.card α ≤ Fintype.card V := by
  -- The restrictions `χ p` to `S` are distinct characters, so independent by Dedekind's lemma.
  let χ (p) := (σ p : F →* Ω).domRestrict S
  have independent : LinearIndependent Ω fun p ↦ ⇑(χ p) :=
    (linearIndependent_monoidHom S Ω).comp χ fun _ _ eq ↦ distinct <|
      algHom_ext_of_adjoin_eq_top top <| forall_mem_range.2 fun c ↦ congr($eq ⟨_, y_mem c⟩)
  -- So the tuples of values span all tuples, and the `ω v` do too.
  have full : span Ω (range ω) = ⊤ := by
    rw [eq_top_iff, ← span_flip_eq_top_iff_linearIndependent.2 independent, Submodule.span_le]
    exact forall_mem_range.2 mem
  simpa using finrank_le_of_span_eq_top full

/-- Let `U` be algebraically independent over `F ⊆ Ω`. If the embedding `ρ` of `F` extends to an
endomorphism `τ` of `Ω` that fixes `U`, then `U` is algebraically independent over `ρ(F)`. -/
theorem _root_.AlgebraicIndependent.range_of_apply_eq {ι : Type} [Algebra M Ω] [Algebra F Ω]
    {U : ι → Ω} (hU : AlgebraicIndependent F U) {ρ : F →ₐ[M] Ω} (τ : Ω →+* Ω)
    (extends_ρ : ∀ r, ρ r = τ (algebraMap F Ω r)) (fixes : ∀ q, τ (U q) = U q) :
    AlgebraicIndependent ρ.range U := by
  have image : AlgebraicIndependent ρ.range fun q ↦ τ (U q) :=
    hU.ringHom_of_comp_eq ρ.rangeRestrict τ ρ.rangeRestrict_surjective τ.injective
      (RingHom.ext extends_ρ)
  simpa only [fixes] using image

/-- **One derivation for all conjugates under inertia.** Let `L = M k` be a finite extension of a
field `M` of characteristic zero, generated by a number field `k`, and let `u` be a real valuation
of `L`. Let `y` generate `F / L` with `N` coordinates and equations of degree at most `d`
(`IsIntegralModel`). There are an algebraically closed extension `Ω` of `L` with a valuation `W`,
a finite family `X` in `Ω`, an embedding `ε` of `F` with a finite set `S` of conjugates `ρ` under
the inertia group of `W` over `M(X)`, and factors `a ρ ∈ Ω`, as follows.
* `W` extends `u`, and `X` is a transcendence basis of `Ω / M` with independent residues.
* If a derivation `D` of `F / L` takes `y` to polynomials in `y` over the ring of `u`, some
  derivation `δ` of `Ω / M` with integral values on `X` has `δ ∘ ρ = a ρ · (ρ ∘ D)` for all `ρ`.
* On `L` the sum `∑ a ρ · ρ` is multiplication by `disc k · (d ^ N)!`: the discriminant clears the
  denominators in singling out one embedding of `k`, and at most `d ^ N` of the `ρ` fix `L`, so
  their number divides the factorial. -/
theorem IsIntegralModel.exists_derivation_conjugate_eq_mul [CharZero M] [Algebra M L]
    [FiniteDimensional M L] [Algebra L F] [IsScalarTower M L F]
    {k N : Type} [Field k] [NumberField k] [Algebra k L] [Fintype N]
    (generates : adjoin M (range (algebraMap k L)) = ⊤) {u : Valuation L ℝ≥0} {d : ℕ}
    {y : N → F} (model : IsIntegralModel d u.valuationSubring y) :
    ∃ (Ω κ : Type) (_ : Field Ω) (_ : IsAlgClosed Ω)
      (_ : Algebra L Ω) (_ : Algebra M Ω) (_ : IsScalarTower M L Ω) (_ : Fintype κ)
      (W : Valuation Ω ℝ≥0) (X : κ → Ω) (ε : F →ₐ[M] Ω),
      let S := orbit (W.valuationSubring.inertia Gal(Ω/adjoin M (range X))) ε
      ∃ (_ : Fintype S) (a : S → Ω),
        W.comap (algebraMap L Ω) = u ∧ W.IsGaussFamily M X ∧ IsTranscendenceBasis M X ∧
        (∀ D : Derivation L F F, (∀ c, D (y c) ∈ Algebra.adjoin u.valuationSubring (range y)) →
          ∃ δ : Derivation M Ω Ω, (∀ q, W (δ (X q)) ≤ 1) ∧
            ∀ (ρ : S) r, δ (ρ.1 r) = a ρ * ρ.1 (D r)) ∧
        ∀ r, ∑ ρ, a ρ * ρ.1 (algebraMap L F r) =
          algebraMap L Ω (discr k * (d ^ Fintype.card N)! * r) := by
  -- Deform coordinates `t` to `H = t + ∑ U f`. The terms `f` are the multiples of the monomials
  -- `ω v` by an integral basis `B` of `k`, as in Weil's restriction of scalars. Let `X = (U, H)`.
  classical
  let B := RingOfIntegers.basis k
  let ω (v : N → Fin d) := ∏ c, y c ^ (v c : ℕ)
  let f (w : _ × _) := algebraMap k L (B w.1) • ω w.2
  let S := Algebra.adjoin u.valuationSubring (range y)
  have y_mem (c) : y c ∈ S := Algebra.subset_adjoin ⟨c, rfl⟩
  have f_mem (w) : f w ∈ S := S.smul_mem (S.prod_mem fun c _ ↦ pow_mem (y_mem c) _)
    ⟨_, u.le_one_of_isIntegral (B w.1).isIntegral_coe.algebraMap⟩
  -- The `t = y ∘ I` are a Gauss basis at a component `v` of the special fibre. The variables `U`
  -- are a Gauss basis of `Ω / F` at an extension `W` of `v`.
  obtain ⟨v, I, rfl, integral : ∀ a ∈ S, v a ≤ 1, ht : v.IsGaussFamily L (y ∘ I),
    basis_t : IsTranscendenceBasis L (y ∘ I)⟩ := model.exists_isGaussFamily
  let t := y ∘ I
  obtain ⟨Ω, _, _, _, W, U, rfl, hU : W.IsGaussFamily F U, basis_U : IsTranscendenceBasis F U⟩ :=
    exists_isAlgClosed_isGaussFamily v (_ × _)
  algebraize [(algebraMap F Ω).comp (algebraMap L F), (algebraMap F Ω).comp (algebraMap M F)]
  have : IsScalarTower M L Ω := .to₁₂₄ M L F Ω
  let ε := IsScalarTower.toAlgHom M F Ω
  let H (i) := ε (t i) + ∑ w, U (w, i) * ε (f w)
  let X := Sum.elim U H
  -- So `X` is a Gauss family, with as many members as the transcendence basis `(t, U)`.
  have gauss : W.IsGaussFamily L X := ht.sumElim_add_sum_mul hU fun w ↦ integral _ (f_mem w)
  have basis : IsTranscendenceBasis M X := (Algebra.IsAlgebraic.isTranscendenceBasis_iff M L).2 <|
    gauss.algebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
      (basis_t.sumElim_comp basis_U).cardinalMk_eq_trdeg.ge
  -- The conjugates `ρ p = τ p ∘ ε` under the inertia group `G` are finitely many. As the `τ p`
  -- fix `U` and `H`, the conjugates satisfy the equations that define `H`.
  have : Algebra.IsAlgebraic (adjoin M (range X)) Ω := basis.isAlgebraic_field
  let G := W.valuationSubring.inertia Gal(Ω/adjoin M (range X))
  have : Algebra.EssFiniteType L F := .of_adjoin_eq_top (finite_range y) model.top
  have : Algebra.EssFiniteType M F := .comp M L F
  let := (finite_orbit_algHom G ε).fintype
  let ρ (p : orbit G ε) := p.1
  have conjugate (p) : ∃ τ : G, ∀ r, ρ p r = τ.1 (ε r) := p.2.imp fun _ eq r ↦ congr($eq r).symm
  choose τ hρ using conjugate
  have fixes (p q) : (τ p).1 (X q) = X q := (τ p).1.commutes ⟨_, subset_adjoin _ _ ⟨q, rfl⟩⟩
  have fixes_U (p q) : (τ p).1 (U q) = U q := fixes p (.inl q)
  have equations (p i) : ρ p (t i) + ∑ w, U (w, i) * ρ p (f w) = H i := by
    simpa [X, H, hρ, fixes_U] using fixes p (.inr i)
  -- Let `e p` be the restriction to `k`. The conjugates `σ p` that fix `k` fix `L = M k`.
  let e (p) : k →+* Ω := ((ρ p : F →+* Ω).comp (algebraMap L F)).comp (algebraMap k L)
  let e₀ := (algebraMap L Ω).comp (algebraMap k L)
  let α₀ := {p // e p = e₀}
  have : Nonempty α₀ := ⟨⟨ε, mem_orbit_self ε⟩, rfl⟩
  have over_L (p : α₀) : ∀ r, ρ p (algebraMap L F r) = algebraMap L Ω r :=
    AlgHom.congr_fun <| algHom_ext_of_adjoin_eq_top generates
      (f := (ρ p).comp (IsScalarTower.toAlgHom M L F)) (g := IsScalarTower.toAlgHom M L Ω)
      (forall_mem_range.2 (RingHom.congr_fun p.2))
  let σ (p : α₀) : F →ₐ[L] Ω := ⟨ρ p, over_L p⟩
  -- Inertia keeps the residues of `y`. So by Nakayama's lemma the members of `S` are integral
  -- combinations of the `ω v`, with the same coefficients under all `σ p`.
  have near (p c) : ρ p (y c) - ε (y c) ∈ W.valuationSubring.nonunits :=
    hρ p _ ▸ (τ p).2 _ (integral _ (y_mem c))
  have spanned (x : S) : (σ · x) ∈ span W.valuationSubring (range fun v p ↦ σ p (ω v)) :=
    model.mem_span_of_add_sum_mul_eq (σ := σ) rfl integral ht hU f_mem (near ·) (equations ·) x.2
  -- So the `σ p`, being independent characters, are at most as many as the `ω v`.
  have distinct : σ.Injective := fun _ _ eq ↦ by ext r; exact congr($eq r)
  have few : Fintype.card α₀ ≤ d ^ Fintype.card N := by
    simpa using card_algHom_le_of_mem_span model.top (S := S.toSubmonoid) y_mem distinct
      fun x ↦ Submodule.span_le_restrictScalars W.valuationSubring Ω _ (spanned x)
  obtain ⟨n, hn : (d ^ Fintype.card N)! = Fintype.card α₀ * n⟩ :=
    Nat.dvd_factorial Fintype.card_pos few
  -- Let the factor `a p` be `n · disc k` if `ρ p` fixes `k`, and zero otherwise. Each conjugate
  -- that fixes `k` contributes `n · disc k · r` to the weighted sum.
  have := Algebra.charZero_of_charZero M Ω
  let a (p) : ℤ := if e p = e₀ then n * discr k else 0
  have total (r) := calc ∑ p, a p * ρ p (algebraMap L F r)
    _ = ∑ p : α₀, n * discr k * ρ p (algebraMap L F r) := by
      simpa [a, ← Finset.sum_filter] using Finset.sum_subtype _ (by simp) _
    _ = algebraMap L Ω (discr k * (d ^ Fintype.card N)! * r) := by
      simp [over_L, hn, mul_assoc, mul_left_comm (discr k : Ω)]
  refine ⟨Ω, _, _, ‹_›, _, _, ‹_›, inferInstance, W, X, ε, ‹_›, (a ·), rfl,
    gauss.restrictScalars M, basis, fun D keeps ↦ ?_, total⟩
  -- For `x ∈ S` the derivative `D x` lies in `S`, so `a · D x` is an integral combination of the
  -- terms `f` on all conjugates: the basis `B` singles out `e₀` up to the factor `disc k`.
  let T := span W.valuationSubring (range fun w p ↦ ρ p (f w))
  have cut {x} (hx : x ∈ S) : (fun p ↦ ρ p (a p • D x)) ∈ T := by
    have stable : D x ∈ S := (D.restrictScalars _).apply_mem_of_mem_adjoin
      Algebra.subset_adjoin (forall_mem_range.2 keeps) hx
    have singled : (fun p ↦ if e p = e₀ then discr k * ρ p (D x) else 0) ∈ T := by
      simpa [T, f, e, B, Algebra.smul_def] using
        ite_discr_mul_mem_span e e₀ (ρ · (D x)) (fun v p ↦ ρ p (ω v)) (spanned ⟨_, stable⟩)
    simpa [a, mul_assoc, Pi.mul_def, apply_ite (ρ _)] using nsmul_mem singled n
  -- So is the derivative of the equation for `H i`, since `U` is integral.
  have mem (i) : (fun p ↦ ρ p (a p • D (t i)) + ∑ w, U (w, i) * ρ p (a p • D (f w))) ∈ T := by
    have scaled (w) : (fun p ↦ U (w, i) * ρ p (a p • D (f w))) ∈ T :=
      T.smul_mem ⟨U (w, i), hU.le_one _⟩ (cut (f_mem w))
    simpa only [Finset.sum_fn] using! add_mem (cut (y_mem (I i)))
      (sum_mem fun w (_ : w ∈ Finset.univ) ↦ scaled w)
  -- As `τ p` fixes `U`, the family `U` stays independent over the image of `ρ p`. Hence some `δ`,
  -- integral on `X`, extends `a p · D` along every conjugate.
  have free (p) : AlgebraicIndependent (ρ p).range U :=
    hU.algebraicIndependent.range_of_apply_eq (τ p).1 (hρ p) (fixes_U p)
  obtain ⟨δ, integral_X, extends_D : ∀ p r, δ (ρ p r) = ρ p (a p • D r)⟩ :=
    exists_derivation_extends_of_mem_span free basis equations
      (D := (a · • D.restrictScalars M)) mem
  exact ⟨δ, integral_X, fun p r ↦ (extends_D p r).trans (by simp [ρ])⟩

end FunctionField

/-! ### Sums of conjugate points -/

namespace AbelianVariety

open IsDedekindDomain

variable {A : AbelianVariety K}

/- The top form `m` has the constant value `κ` on the invariant fields, and `c` is one of its smooth
multipliers over `M`. -/
variable [NumberField K] [NumberField M] [Algebra K M] [Algebra K F]
  {m : TopFormModel K A.functionField A.dim}
  {κ : K} (value : formPairing A.invariantVectorField (m.formIn K _) = algebraMap K _ κ)
  {c : M} (hc : c ∈ multiplierModule m (algebraMap K M))
include value hc

/-- **An invariant form is integral at a point fixed by inertia.** Let the top form `m` have the
value `κ` on the invariant vector fields, and let `c m` be regular on all valuation rings
essentially smooth over `𝓞 M`. Let `Ω` be algebraically closed, let its valuation `W` lie above a
prime of `M`, and let the derivations `δ` be integral on a finite transcendence basis `X` of `Ω / M`
on which `W` is the Gauss norm. Let the inertia group over `M(X)` fix the point `P ∈ A(Ω)`, and let
the rows of `μ` be its logarithmic derivatives along `δ`. Then `c κ det μ`, the value of `c m` on
these logarithmic derivatives, is integral at `W`. -/
theorem valuation_mul_det_le_one_of_forall_inertia [Algebra K Ω] [Algebra M Ω]
    [IsScalarTower K M Ω] [IsAlgClosed Ω]
    {W : Valuation Ω ℝ≥0} {w : HeightOneSpectrum (𝓞 M)}
    (above : W.valuationSubring.LiesOver w.valuationRing) {ι : Type} [Fintype ι]
    {X : ι → Ω} (gauss : W.IsGaussFamily M X) (basis : IsTranscendenceBasis M X)
    {δ : Fin A.dim → Derivation M Ω Ω} (hδ : ∀ l q, W (δ l (X q)) ≤ 1)
    {P : A.points (algebraMap K Ω)} {μ : Matrix _ _ Ω}
    (moves : ∀ l, A.logDeriv ((δ l).restrictScalars K) P = μ.row l)
    (invariant : ∀ σ ∈ W.valuationSubring.inertia Gal(Ω/adjoin M (Set.range X)), σ • P = P) :
    W (algebraMap M Ω c * (algebraMap K Ω κ * μ.det)) ≤ 1 := by
  -- Unless the determinant is zero, the point is generic: it is given by an embedding `Q`.
  obtain zero | ne := eq_or_ne μ.det 0
  · simp [zero]
  obtain ⟨Q, rfl⟩ := A.mem_range_pointOfEmbedding_of_det_ne_zero moves ne
  -- Its image generates a copy `E` of `M(A)`, which inertia fixes.
  let E := adjoin M (Set.range Q)
  obtain ⟨i, top, hi⟩ := exists_algHom_of_adjoin_range_eq (E := E) rfl
  have hE : IsFieldBaseChange M i := .of_isAlgebraic top
  have := hE.fg inferInstance
  have fixed : E ≤ (W.valuationSubring.inertiaField (adjoin M (.range X))).restrictScalars M :=
    adjoin_le_iff.2 <| Set.range_subset_iff.2 fun f ⟨σ, hσ⟩ ↦ by
      have fixes : σ • Q = Q :=
        pointOfEmbedding_injective ((mapPoints_pointOfEmbedding ..).symm.trans (invariant σ hσ))
      exact AlgHom.congr_fun fixes f
  -- The form is `coeff · d coord₁ ∧ ⋯ ∧ d coord_g`; evaluate it on the derivations.
  have jacobian_eq : i m.coeff * jacobian δ (i <| m.coord ·) = algebraMap K Ω κ * μ.det := by
    simpa [hi, Function.comp_def] using! A.mul_jacobian_eq_mul_det moves value
  algebraize [i.toRingHom]
  rw [← jacobian_eq]
  exact gauss.valuation_mul_jacobian_le_one basis above fixed hδ (hc hE.isDisjointCompositum)

/-- **An invariant form is nearly integral on logarithmic derivatives along integral derivations.**
Let the top form `m` on the abelian variety `A` over `K` have the value `κ` on the invariant vector
fields. Let `c ∈ M` make `c m` regular on all valuation rings essentially smooth over `𝓞 M`. Let
`L = M k` for a number field `k`, and let `v` be a prime of `L`. Let `y` be a model of `F / L` at
`v` with `N` coordinates and equations of degree at most `d` (`IsIntegralModel`), and let `g`
derivations `D` take `y` to integral polynomials in `y`. Let the logarithmic derivatives of a point
`P ∈ A(F)` along `D` be the rows of a matrix `ν` over `L`. Then `(disc k · (d ^ N)!) ^ g` times the
value `c κ det ν` of `c m` on them is integral at `v`. -/
theorem valuation_mul_det_le_one [NumberField L] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    [Algebra L F] [IsScalarTower K L F] {k N : Type} [Field k] [NumberField k] [Algebra k L]
    [Fintype N] (generates : adjoin M (.range (algebraMap k L)) = ⊤)
    {v : HeightOneSpectrum (𝓞 L)} {d : ℕ} {y : N → F}
    (model : IsIntegralModel d v.realValuation.valuationSubring y)
    {D : Fin A.dim → Derivation L F F}
    (integral : ∀ r c, D r (y c) ∈ Algebra.adjoin v.realValuation.valuationSubring (.range y))
    {ν : Matrix _ _ L} {P : A.points (algebraMap K F)}
    (velocity : ∀ r, A.logDeriv ((D r).restrictScalars K) P = algebraMap L F ∘ ν r) :
    v.realValuation (algebraMap M L c * (algebraMap K L κ *
      ((discr k * (d ^ Fintype.card N)!) ^ A.dim * ν.det))) ≤ 1 := by
  -- Take an orbit of embeddings `ρ` of `F` along which integral derivations `δ` extend `a ρ · D`.
  algebraize [(algebraMap L F).comp (algebraMap M L)]
  obtain ⟨Ω, _, _, _, _, _, _, _, W, X, ε, _, a, above, gauss, basis, extend, total⟩ :=
    model.exists_derivation_conjugate_eq_mul generates
  choose δ δ_le along using fun r ↦ extend (D r) (integral r)
  let G := W.valuationSubring.inertia Gal(Ω/adjoin M (Set.range X))
  algebraize [(algebraMap L Ω).comp (algebraMap K L)]
  have : IsScalarTower K M Ω := .to₁₂₄ K M L Ω
  have : IsScalarTower K M F := .to₁₂₄ K M L F
  have above_v : W.valuationSubring.LiesOver v.valuationRing := by
    rw [← v.valuationSubring_realValuation, ← above]
    rfl
  -- The logarithmic derivatives of the conjugates `Q ρ` of `P` are `a ρ · ρ ν`. They add up to the
  -- rows of `μ = disc k · n! · ν`.
  let Q (ρ : orbit G ε) := A.mapPoints (ρ.1.restrictScalars K) P
  let μ := (discr k * (d ^ Fintype.card N)! : L) • ν
  have moves (r ρ) : A.logDeriv ((δ r).restrictScalars K) (Q ρ) =
      fun i ↦ a ρ * ρ.1 (algebraMap L F (ν r i)) := by
    rw [A.logDeriv_mapPoints _ (a ρ • RingHom.toSemilinearMap _) (D := (D r).restrictScalars K)
      (along r ρ), velocity]
    rfl
  have sum_moves (r) : A.logDeriv ((δ r).restrictScalars K) (∑ ρ, Q ρ) =
      ((algebraMap L Ω).mapMatrix μ).row r := funext fun i ↦ by
    simpa only [map_sum, moves, Finset.sum_apply] using! total (ν r i)
  -- The sum of the conjugates is fixed by inertia, which permutes them.
  have invariant (σ) (hσ : σ ∈ G) : σ • ∑ ρ, Q ρ = ∑ ρ, Q ρ := by
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (toPerm (⟨σ, hσ⟩ : G)) _ _ fun ρ ↦ A.mapPoints_mapPoints ..
  calc _ = W (algebraMap M Ω c * (algebraMap K Ω κ * ((algebraMap L Ω).mapMatrix μ).det)) := by
        rw [← above, ← RingHom.map_det, det_smul]
        simp [← IsScalarTower.algebraMap_apply]
    _ ≤ 1 := A.valuation_mul_det_le_one_of_forall_inertia value hc above_v.under gauss basis δ_le
        sum_moves invariant

end AbelianVariety

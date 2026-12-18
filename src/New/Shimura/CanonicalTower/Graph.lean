import Lib.Elimination.Arithmetic.Height
import Lib.Hermitian.SliceConjugation.Graph
import Lib.Optimal.PilaZannier.LargeOrbits
import Lib.NumberField.Discriminant.SmallField
import New.Shimura.CanonicalTower.SpecialEquations

/-!
# Graphs of small morphisms

This file shows, with bounds, that morphisms of Shimura data and Hecke correspondences are algebraic
over small number fields, like `Φ_N(j(τ), j(N τ)) = 0`; without the bounds this is known. The Szpiro
bound uses it to move a point into general position and back, and the bound for Galois orbits to
pass from a given embedding to a tower. Let `θ`, `θ'` embed quotients `Γ \ X`,
`Γ' \ X'` of hermitian symmetric domains, let `α` be a rational homomorphism of their Lie algebras
that maps `X` into `X'`, and let `y ∈ X`. Let a term `σ s` of a fast growing sequence
(`GrowthScale`), one step of which outgrows Ackermann's function (`Absorbs (ack 4)`), bound `θ`,
`θ'` and the denominator of the projection onto the graph of `α`; *small* means at most `σ (s + c)`.
The graph is a special subvariety, so it has small equations. Hence:

* `exists_proportional_comp`: an automorphism of `ℂ` that fixes the small algebraic numbers carries
  the pair of projective points `(θ y, θ' (α y))` to `(θ x, θ' (α x))` for some `x ∈ X`.
* `proportional_comp_smul`: so it commutes with a Hecke map `α` that has `α Γ α⁻¹ ⊆ Γ'`.
* `hasRatiosIn_smallPolyRoots_mulVec`: the affine coordinates of `θ' (α y)` are *small roots* over
  any coordinates `w` of `θ y`, that is, roots of nonzero `F(w, T)`, for small integer polynomials
  `F`.
* `exists_isDefinedOver_finrank_le`: if `θ'` is the lowest model of a tower with a small generator
  `ζ`, the degree of `α y` in the tower is at most linear in that of `θ y`.
* `absLogHeight_mulVec_le`: for a Hecke map `α`, `h(θ' (α y))` is at most linear in `h(θ y)`.
* `hasRatiosIn_mulVec`: if also `α Γ α⁻¹ ⊆ Γ'`, then `θ' (α y)` is defined over the field of `θ y`
  and the small numbers.

Reference: morphisms of Shimura data are algebraic and defined over number fields: Milne,
Introduction to Shimura varieties, 2005, Remark 13.8; Deligne, Travaux de Shimura, 1971;
conjugation: Milne 1983; degrees of special subvarieties: Daw, Javanpeykar, Kühne 2018, Theorem 1.3.
-/

open Matrix Module NumberField Set Size

open IntermediateField (adjoin subset_adjoin)

namespace HermitianDatum

variable {n n' : ℕ} {D : HermitianDatum n} {D' : HermitianDatum n'} {σ : GrowthScale} {s : ℕ}

/-- Let `N α` and `N α⁻¹` be integral for some `1 ≤ N ≤ σ s`, where `α` is a rational automorphism
of the domain and `σ` a fast growing sequence. Then the entries of the Killing-orthogonal projection
of `𝔤 ⊕ 𝔤` onto the graph of `α` have a common denominator at most `σ (s + 1)` (in the proof,
`2 N`). -/
theorem den_graphOn_le_of_mem_autDenLE {α} (hα : α ∈ D.autDenLE (σ s)) :
    (D.prod D).den (graphOn ⊤ α.1) ≤ σ (s + 1) := by
  -- The blocks of twice the projection are `1`, `α` and `α⁻¹`, whose denominators divide `N`.
  obtain ⟨aut, N, N_le, hecke⟩ := hα
  have one : (1 : Matrix (Fin n) (Fin n) ℚ).den ∣ N := by simp
  have blocks : ∀ i j, (fromBlocks 1 α⁻¹.1 α.1 1 i j).den ∣ N
    | .inl i, .inl j | .inr i, .inr j => den_dvd_iff.1 one i j
    | .inl i, .inr j => den_dvd_iff.1 hecke.inv.den_dvd i j
    | .inr i, .inl j => den_dvd_iff.1 hecke.den_dvd i j
  have dvd : (D.prod D).den (graphOn ⊤ α.1) ∣ 2 * N := den_dvd_iff.2 fun i j ↦ by
    rw [aut.proj_graphOn]
    exact (Rat.mul_den_dvd ..).trans (mul_dvd_mul (by simp) (blocks ..))
  exact (Nat.le_of_dvd (by positivity [hecke.pos]) dvd).trans (by small)

namespace Model.SizeLE

variable {P : D.Model} {y : Fin n → ℝ} (h : P.SizeLE (σ s)) (hσ : σ.Absorbs (ack 4))
include h hσ

section Morphism

variable {P' : D'.Model} {α : Matrix (Fin n') (Fin n) ℚ}
  (h' : P'.SizeLE (σ s)) (hα : D.IsMorphism D' (α.map (↑)))
  (den : (D.prod D').den (graphOn ⊤ α) ≤ σ (s + 1))
include h' hα den

/-- The nonzero multiples of the Segre products `θ x ⊗ θ' (α x)`, `x ∈ X`, form a constructible set
of size `g = σ (s + 300000)` (`IsSmallConstructible`): membership depends only on which integer
polynomials of size `g` (degree at most `g`, `ℓ¹` norm at most `2 ^ g`) vanish at the coordinates of
the point and algebraic numbers with equations of size `g`. Here `σ s` bounds the models `θ`, `θ'`,
and `σ (s + 1)` the denominator of the projection onto the graph of `α`. The offset is crude. -/
theorem isSmallConstructible_graph : IsSmallConstructible (σ (s + 300000))
    (coneOver (fun x => segreProduct (P.θ x) (P'.θ (α.map (↑) *ᵥ x))) D.domain) := by
  -- It is the cone over the subdomain `S` of the graph, which small equations cut out in the small
  -- cone of the product.
  let S := (D.prod D').subdomain (graphOn ⊤ α)
  have graph (x) : Fin.append x (α.map (↑) *ᵥ x) ∈ (graphOn ⊤ α).realSpan := by
    simp [append_mem_realSpan_graphOn]
  have S_eq : S = (fun x => Fin.append x (α.map (↑) *ᵥ x)) '' D.domain := by
    refine subset_antisymm (fun z ⟨hz, mem⟩ => ?_)
      (image_subset_iff.2 fun x hx => ⟨(hα.isNormalisedSubalgebra_graphOn hx).mem, graph x⟩)
    obtain ⟨x, hx, x', -, rfl⟩ := domain_prod.subset hz
    exact ⟨x, hx, congrArg _ (append_mem_realSpan_graphOn.1 mem).2.symm⟩
  have product : (P.prod P').SizeLE (σ (s + 100)) := h.prod hσ.id_of_ack h'
  let t := s + 100 + 10 ^ 5
  have equations :
      (P.prod P').toQuasiProjectiveModel.HasEquationsOfSize (σ t) (Zariski.orbit (P.prod P').Γ S) :=
    product.hasEquationsOfSize_orbit
      (hα.isNormalisedSubalgebra_graphOn base_mem_domain).isSubalgebra (by small) hσ
      ⟨_, S_eq.ge ⟨_, base_mem_domain, rfl⟩⟩
  have cone :
      IsSmallConstructible (σ (t + 2)) (coneOver (P.prod P').θ (Zariski.orbit (P.prod P').Γ S)) :=
    (equations.mono (by small) le_rfl).isConstructibleOfSize_cone
      (product.of_le le_self_add).card_le (product.isSmallConstructible.of_le (by omega))
  rw [(P.prod P').coneOver_orbit (W := S) (sep_subset ..), S_eq] at cone
  simpa only [coneOver, exists_mem_image, segreMap_append] using! cone.of_le (by omega)

/-- **Conjugation preserves the graph.** Let the automorphism `φ` of `ℂ` fix the roots of the
nonzero integer polynomials of size `σ (s + 10 ^ 6)` (`smallPolyRoots`). Then for some `x ∈ X` it
carries the projective point `θ y` to `θ x` and `θ' (α y)` to `θ' (α x)`. -/
theorem exists_proportional_comp (hy : y ∈ D.domain) {φ : ℂ ≃+* ℂ}
    (fixes : ∀ a ∈ smallPolyRoots (σ (s + 10 ^ 6)) ∅, φ a = a) : ∃ x ∈ D.domain,
    Proportional (P.θ x) (φ ∘ P.θ y) ∧
      Proportional (P'.θ (α.map (↑) *ᵥ x)) (φ ∘ P'.θ (α.map (↑) *ᵥ y)) := by
  -- The map `φ` preserves the cone over the Segre products, as the cone is small constructible.
  obtain ⟨x, hx, same⟩ : ∃ x ∈ D.domain,
      Proportional (segreProduct (P.θ x) (P'.θ (α.map (↑) *ᵥ x)))
        (φ ∘ segreProduct (P.θ y) (P'.θ (α.map (↑) *ᵥ y))) :=
    ((h.isSmallConstructible_graph hσ h' hα den).of_le
      (by omega)).ringHom_comp_mem (φ : ℂ →+* ℂ) fixes ⟨y, hy, .rfl⟩
  -- Proportional Segre products have proportional factors.
  rw [comp_segreProduct] at same
  exact ⟨x, hx,
    (proportional_segreProduct_iff (P.ne_zero x hx) (P'.ne_zero _ (hα.mapsTo hx))).1 same⟩

/-- **The image of a point is algebraic over the point, with bounds.** Let `w` be homogeneous
coordinates of the point `θ y`. Each ratio of coordinates of `θ' (α y)` is a root of a nonzero
polynomial `F(w, T)` in `T`, where `F` is an integer polynomial of degree and logarithmic height at
most `σ (s + 300200)`. Here `σ s` bounds both models, and `σ (s + 1)` the denominator of the graph
of the morphism `α`. -/
theorem hasRatiosIn_smallPolyRoots_mulVec (hy : y ∈ D.domain) {w} (above : Proportional (P.θ y) w) :
    HasRatiosIn (smallPolyRoots (σ (s + 300200)) (range w)) (P'.θ (α.map (↑) *ᵥ y)) := by
  -- The cone `C` over the graph is constructible over the set `S` of the small roots over `w`.
  let φ (x) := P'.θ (α.map (↑) *ᵥ x)
  let C := coneOver (fun x => segreProduct (P.θ x) (φ x)) D.domain
  let S := smallPolyRoots (σ (s + 300000)) (range w)
  have cone : IsConstructibleOfSize (σ (s + 300000)) S C :=
    .mono (h.isSmallConstructible_graph hσ h' hα den) le_rfl
      (smallPolyRoots_mono le_rfl (empty_subset _))
  -- Its fibre over `w` is the cone over the set `F` of the points below `w`, as Segre products are
  -- proportional exactly if their factors are.
  let F := {x ∈ D.domain | Proportional (P.θ x) w}
  have fibre : {v | segreProduct w v ∈ C} = coneOver φ F := ext fun v => exists_congr fun x => by
    rw [mem_sep_iff, and_assoc]
    exact and_congr_right fun hx =>
      proportional_segreProduct_iff (P.ne_zero x hx) (P'.ne_zero _ (hα.mapsTo hx))
  have constructible : IsConstructibleOfSize (σ (s + 300003)) S (coneOver φ F) :=
    fibre ▸ cone.preimage_segreProduct (fun _ => mem_smallPolyRoots_of_mem) id
  -- These points are translates of `y`, so countably many.
  have countable : F.Countable := by
    refine (countable_range fun γ : D.aut ↦ γ • y).mono fun x ⟨hx, below⟩ => ?_
    obtain ⟨γ, -, rfl⟩ : ∃ γ ∈ P.Γ, x = γ • y :=
      (P.proportional_iff y hy x hx).1 (above.trans below.symm)
    exact ⟨γ, rfl⟩
  -- Hence the ratios are small roots over `S`, and so over `w`.
  have roots : HasRatiosIn (smallPolyRoots (σ _) S) (φ y) :=
    constructible.hasRatiosIn_smallPolyRoots_of_countable (finite_smallPolyRoots (finite_range w))
      (by small [h'.card_le]) countable ⟨y, ⟨hy, above⟩, .rfl⟩
  exact roots.mono fun _ root =>
    mem_smallPolyRoots_of_subset_smallPolyRoots hσ.id_of_ack root subset_rfl

end Morphism

/-- **Degrees along a morphism.** Let `σ s` bound the embedding `θ` of `Γ \ X`, the lowest model and
the generator `ζ` of a tower `T` over `X'`, and the denominator of the projection onto the graph of
the morphism `α : X → X'`. If the projective point `θ y` is defined over the number field `k`, then
`α y` is defined in the tower over a number field of degree at most `σ (s + 10 ^ 6) [k : ℚ]`. -/
theorem exists_isDefinedOver_finrank_le {T : D'.CongruenceTower} (h' : T.baseModel.SizeLE (σ s))
    (hζ : T.ζ ∈ smallPolyRoots (σ s) ∅) {α : Matrix _ _ ℚ} (hα : D.IsMorphism D' (α.map (↑)))
    (den : (D.prod D').den (graphOn ⊤ α) ≤ σ s) (hy : y ∈ D.domain)
    {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k] (rational : HasRatiosIn k (P.θ y)) :
    ∃ k', T.IsDefinedOver k' (α.map (↑) *ᵥ y) ∧ finrank ℚ k' ≤ σ (s + 10 ^ 6) * finrank ℚ k := by
  -- Adjoin to `k` all small roots over the affine coordinates of `θ y`. They are few, and include
  -- `ζ` and the ratios of the coordinates of `α y`.
  obtain ⟨i₀, ne : P.θ y i₀ ≠ 0⟩ := Function.ne_iff.1 (P.ne_zero y hy)
  let w := (P.θ y · / P.θ y i₀)
  let K := adjoin k (smallPolyRoots (σ (s + 300200)) (range w))
  have few : (range w).ncard ≤ σ.dim (s + 300200) :=
    (ncard_range_le_card w).trans (by small [hσ.id_of_ack, h.card_le])
  obtain ⟨-, _, degree : finrank k K ≤ σ (s + 300200 + 10)⟩ :=
    normal_and_finrank_le_adjoin_smallPolyRoots (k := k) hσ.id_of_ack (finite_range w) few
      (range_subset_iff.2 fun i ↦ ⟨⟨_, rational i i₀⟩, rfl⟩)
  have defined : T.IsDefinedOver (K.restrictScalars ℚ) (α.map (↑) *ᵥ y) :=
    { mem := hα.mapsTo hy
      finiteDimensional := .trans ℚ k K
      ζ_mem := subset_adjoin _ _ (smallPolyRoots_mono (σ.mono le_self_add) (empty_subset _) hζ)
      hasRatiosIn i j := subset_adjoin _ _ <|
        h.hasRatiosIn_smallPolyRoots_mulVec hσ h' hα (by small [den]) hy (.div ne) i j }
  have := Free.of_divisionRing k K
  refine ⟨_, defined, ?_⟩
  calc finrank ℚ K = finrank k K * finrank ℚ k := by rw [mul_comm, finrank_mul_finrank]
    _ ≤ σ (s + 10 ^ 6) * finrank ℚ k := by
      gcongr
      small

/-! ### Hecke maps

From here on `X' = X`, and `P'` is a second model of a quotient of `X`. The *Hecke map* `α` is a
rational automorphism of `X` with `N α` and `N α⁻¹` integral for some `1 ≤ N ≤ σ s` (`autDenLE`),
and `α • y` is the point `α y`. The group `conjInto α Γ'` is `D.aut ∩ α⁻¹ Γ' α`.
-/

variable {P' : D.Model} {α : GL (Fin n) ℚ}
  {k : IntermediateField ℚ ℂ} (h' : P'.SizeLE (σ s)) (hα : α ∈ D.autDenLE (σ s))
  (hy : y ∈ D.domain)
include h' hα hy

/-- **Conjugation commutes with small Hecke maps.** Let the term `σ s` of a fast growing sequence
bound the embeddings `θ`, `θ'` (`SizeLE`) and the denominator of the rational automorphism `α`,
which conjugates `Γ` into `Γ'` (`le`). Let the automorphism `φ` of `ℂ` fix the roots of the
nonzero integer polynomials of size `σ (s + 10 ^ 6)`, over which the graph of `α`
is defined. If `φ` carries the projective point `θ y` to `θ x`, it carries `θ' (α y)` to
`θ' (α x)`. -/
theorem proportional_comp_smul (le : P.Γ ≤ conjInto α P'.Γ) {φ : ℂ ≃+* ℂ}
    (fixes : ∀ a ∈ smallPolyRoots (σ (s + 10 ^ 6)) ∅, φ a = a) {x} (hx : x ∈ D.domain)
    (carries : Proportional (P.θ x) (φ ∘ P.θ y)) :
    Proportional (P'.θ (α • x)) (φ ∘ P'.θ (α • y)) := by
  -- It carries `α y` to `α z`, where `z = δ x` has the image of `x`.
  obtain ⟨z, hz, same : Proportional (P.θ z) (φ ∘ P.θ y),
      image : Proportional (P'.θ (α • z)) (φ ∘ P'.θ (α • y))⟩ :=
    h.exists_proportional_comp hσ h' hα.1.toIsMorphism (den_graphOn_le_of_mem_autDenLE hα) hy
      fixes
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ ∈ P.Γ, z = δ • x :=
    (P.proportional_iff x hx z hz).1 (carries.trans same.symm)
  -- So `α z = γ α x` has the image of `α x`.
  obtain ⟨γ, hγ, conj⟩ : ∃ γ ∈ P'.Γ, γ.1.toRat * α = α * δ.1.toRat := mem_conjInto.1 (le hδ)
  have moved : α • δ • x = γ • α • x := by
    simpa [mul_smul, Subgroup.smul_def] using congr($conj • x).symm
  rw [moved] at image
  exact (P'.proportional_act hγ (hα.1.mapsTo hx)).trans image

/-- **Hecke maps are defined over small fields.** Let `α` conjugate `Γ` into `Γ'` (`le`), and let
`k` contain the numbers over which the graph of `α` is defined, as in `proportional_comp_smul`. If
the projective point `θ y` is defined over `k`, then so is `θ' (α y)`. -/
theorem hasRatiosIn_mulVec (le : P.Γ ≤ conjInto α P'.Γ)
    (subset : smallPolyRoots (σ (s + 10 ^ 6)) ∅ ⊆ (k : Set ℂ))
    (rational : HasRatiosIn k (P.θ y)) : HasRatiosIn k (P'.θ (α • y)) := by
  -- An automorphism `φ` of `ℂ` over `k` fixes the point `θ y`, hence `θ' (α y)`.
  refine .of_forall_ringEquiv fun φ fixes => ?_
  have fixed : Proportional (P.θ y) (φ ∘ P.θ y) := rational.proportional_comp fixes
  exact h.proportional_comp_smul hσ h' hα hy le (fun a ha => fixes ⟨a, subset ha⟩) hy fixed

/-- **Heights under a Hecke map.** Let `σ s` bound the two models and the denominator of `α`. If
`θ y` is defined over an algebraic extension `k` of `ℚ`, then the absolute logarithmic heights
satisfy `h(θ' (α y)) ≤ σ (s + 10 ^ 6) (h(θ y) + 1)`. -/
theorem absLogHeight_mulVec_le [Algebra.IsAlgebraic ℚ k] (rational : HasRatiosIn k (P.θ y)) :
    absLogHeight (P'.θ (α • y)) ≤ σ (s + 10 ^ 6) * (absLogHeight (P.θ y) + 1) := by
  -- The affine coordinates of `θ' (α y)` are small roots over those of `θ y`, and taking small
  -- roots increases heights at most linearly.
  let v := P'.θ (α • y)
  obtain ⟨i₀, ne : P.θ y i₀ ≠ 0⟩ := Function.ne_iff.1 (P.ne_zero y hy)
  obtain ⟨j₀, ne' : v j₀ ≠ 0⟩ := Function.ne_iff.1 (P'.ne_zero _ (hα.1.mapsTo hy))
  have root : HasRatiosIn (smallPolyRoots (σ (s + 300200)) (range (P.θ y · / P.θ y i₀))) v :=
    h.hasRatiosIn_smallPolyRoots_mulVec hσ h' hα.1.toIsMorphism
      (den_graphOn_le_of_mem_autDenLE hα) hy (.div ne)
  rw [absLogHeight_eq_affineAbsLogHeight_div ne, absLogHeight_eq_affineAbsLogHeight_div ne']
  grw [affineAbsLogHeight_le_of_mem_smallPolyRoots (by small [h'.card_le]) (root · j₀)
    fun i ↦ (rational.isIntegral i i₀).isAlgebraic]
  exact mul_le_mul_of_nonneg_right (mod_cast σ.mono (by omega))
    (add_nonneg (affineAbsLogHeight_nonneg _) zero_le_one)

end Model.SizeLE

end HermitianDatum

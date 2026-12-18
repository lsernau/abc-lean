import Lib.MixedDomain.Adjoint

/-!
# Morphisms of mixed data

This file defines morphisms of mixed Shimura data and shows how subdomains behave under them. A
morphism `φ` from `M` to `M'` is an integral homomorphism of their Lie algebras
`P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W` with a map of the domains that is compatible with the Hodge cocharacters `μ`.
For a rational subalgebra `U`, the special subdomain is the set of points with `μ ∈ U_ℂ`, and the
slice through `p` is the set with `μ - μ(p) ∈ U_ℂ`. As these conditions are linear in `μ`, the
preimage of either set is the set of the same type for the preimage of `U`
(`Hom.specialSubdomain_comap`, `Hom.slice_comap`), and `φ` maps the Mumford–Tate algebra of a point
onto that of its image (`Hom.mumfordTateAlgebra_apply`). Examples are the automorphisms
(`Aut.toHom`) and compatible triples of maps on `𝔢`, `V` and `W` (`Hom.blockDiagonal`).
`Lib.MixedDomain.Slice.Special` builds on this file.

Reference: Gao, *Towards the André-Oort conjecture for mixed Shimura varieties*, 2017 (arXiv
1310.1302), Def. 2.7, Prop. 2.9.
-/

open Matrix

noncomputable section

namespace PolarizedMixedDatum

variable {n n' n'' : ℕ} {α α' α'' β β' β'' : Type}
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {M : PolarizedMixedDatum n α β}
  [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β'] {M' : PolarizedMixedDatum n' α' β'}
  [Fintype α''] [DecidableEq α''] [Fintype β''] [DecidableEq β'']
      {M'' : PolarizedMixedDatum n'' α'' β''}
  {U : LieSubalgebra ℚ (M.LieAlg ℚ)} {U' : LieSubalgebra ℚ (M'.LieAlg ℚ)} {p : M.Point}

variable (M M') in
/-- A morphism of mixed data: a homomorphism of their Lie algebras with an integer matrix, together
with a map of the domains that is compatible with the Hodge cocharacters. -/
structure Hom where
  /-- The map of complex Lie algebras. -/
  complex : M.LieAlg ℂ →ₗ⁅ℂ⁆ M'.LieAlg ℂ
  /-- Its matrix, which has integer entries. -/
  matrix : Matrix M'.Index M.Index ℤ
  /-- The map of points. -/
  toFun : M.Point → M'.Point
  /-- The integer matrix represents the map of complex Lie algebras. -/
  matrix_mulVec : ∀ a, matrix.map (↑) *ᵥ a = complex a
  /-- The domain of `M` is mapped into the domain of `M'`. -/
  mapsTo : Set.MapsTo toFun M.domain M'.domain
  /-- The Hodge cocharacter of the image is the image of the Hodge cocharacter. -/
  μ_toFun : ∀ p, (toFun p).μ = complex p.μ

namespace Hom

instance : CoeFun (M.Hom M') fun _ => M.Point → M'.Point := ⟨toFun⟩

variable (φ : M.Hom M')

/-! ### Subalgebras, subdomains and slices -/

/-- The map of complex Lie algebras is the complexification of the rational linear map with the
matrix `φ.matrix`. -/
theorem complex_eq : φ.complex.toLinearMap =
    ((φ.matrix.map ((↑) : ℤ → ℚ)).map (algebraMap ℚ ℂ)).mulVecLin :=
  LinearMap.ext fun a => (φ.matrix_mulVec a).symm.trans (by simp [Function.comp_def])

/-- The homomorphism of rational Lie algebras given by the matrix of a morphism. -/
def lie : M.LieAlg ℚ →ₗ⁅ℚ⁆ M'.LieAlg ℚ where
  toLinearMap := (φ.matrix.map (↑)).mulVecLin
  map_lie' {a b} := by
    let f := Rat.castHom ℂ
    have cast (a : M.LieAlg ℚ) : f ∘ (φ.matrix.map (↑) *ᵥ a) = φ.complex (f ∘ a) :=
      (ratCast_comp_mulVec ..).trans (LinearMap.congr_fun φ.complex_eq _).symm
    refine f.injective.comp_left ?_
    simp [cast, LieAlg.map_lie]

theorem lie_apply (a : M.LieAlg ℚ) : φ.lie a = φ.matrix.map (↑) *ᵥ a := rfl

/-- A morphism commutes with applying a `ℚ`-linear form `ℓ : ℂ → ℚ` to all coordinates of a
vector. -/
theorem map_complex (a : M.LieAlg ℂ) (ℓ : ℂ →ₗ[ℚ] ℚ) : ℓ ∘ φ.complex a = φ.lie (ℓ ∘ a) :=
  (congrArg _ (LinearMap.congr_fun φ.complex_eq a)).trans (comp_map_mulVec ..)

/-- The complex span of the image of `U` is the image of its complex span. -/
theorem complexSpan_map :
    (U.map φ.lie).complexSpan = U.complexSpan.map φ.complex.toLinearMap :=
  φ.complex_eq ▸ Submodule.piBaseChange_map ..

/-- The complex span of the preimage of `U'` is the preimage of its complex span. -/
theorem complexSpan_comap :
    (U'.comap φ.lie).complexSpan = U'.complexSpan.comap φ.complex.toLinearMap := by
  ext a
  simp [Submodule.mem_piBaseChange_iff_forall_comp_mem, φ.map_complex]

/-- Within the domain, the preimage of the special subdomain of `U'` is the special subdomain of the
preimage of `U'`. -/
theorem specialSubdomain_comap :
    specialSubdomain (U'.comap φ.lie) = M.domain ∩ φ ⁻¹' specialSubdomain U' := by
  ext p
  simp +contextual [specialSubdomain, complexSpan_comap, μ_toFun, φ.mapsTo _, -mem_domain_iff]

/-- A morphism maps the special subdomain of `U` into the special subdomain of the image of `U`. -/
theorem mapsTo_specialSubdomain :
    Set.MapsTo φ (specialSubdomain U) (specialSubdomain (U.map φ.lie)) := fun p hp =>
  ⟨φ.mapsTo hp.1, φ.complexSpan_map.ge ⟨p.μ, hp.2, (φ.μ_toFun p).symm⟩⟩

/-- Within the domain, the preimage of the slice of a rational subalgebra `U'` through `φ p` is the
slice of the preimage of `U'` through `p`. The slice of `U` through `p` is the set of points `q`
with `μ(q) - μ(p) ∈ U_ℂ`. -/
theorem slice_comap : slice (U'.comap φ.lie) p = M.domain ∩ φ ⁻¹' slice U' (φ p) := by
  ext q
  simp +contextual [Cocharacter.sliceOf, complexSpan_comap, μ_toFun, φ.mapsTo _, -mem_domain_iff]

/-- **Functoriality of the Mumford–Tate algebra.** The Mumford–Tate algebra of the image of a point
is the image of its Mumford–Tate algebra. -/
theorem mumfordTateAlgebra_apply : mumfordTateAlgebra (φ p) = (mumfordTateAlgebra p).map φ.lie :=
  eq_of_forall_ge_iff fun _ => by
    simp [LieSubalgebra.map_le_iff_le_comap, mumfordTateAlgebra_le_iff, complexSpan_comap, μ_toFun]

/-! ### Composition and examples -/

/-- The composite of two morphisms. -/
def comp (ψ : M'.Hom M'') (φ : M.Hom M') : M.Hom M'' where
  complex := ψ.complex.comp φ.complex
  matrix := ψ.matrix * φ.matrix
  toFun := ψ ∘ φ
  matrix_mulVec a := by simp [map_mul_intCast, ← mulVec_mulVec, matrix_mulVec]
  mapsTo := ψ.mapsTo.comp φ.mapsTo
  μ_toFun p := by simp [μ_toFun]

/-- The morphism that fixes `w` and is given by integer matrices `γ` on `𝔢`, `g` on `V` and `c` on
`W`. Here `γ` is a morphism of the pure data, and the brackets `𝔢 × V → V` and `V × V → W` are
respected. It maps a point `(y, v, s)` to `(γ y, g v, c s)`. Examples are the projections of a
product and the multiplication by an integer in the fibres. -/
def blockDiagonal (γ : Matrix (Fin n') (Fin n) ℤ) (g : Matrix (α' ⊕ α') (α ⊕ α) ℤ)
    (c : Matrix β' β ℤ) (pure : M.pure.IsMorphism M'.pure (γ.map (↑)))
    (rep : ∀ x v, M'.rep ℂ (γ.map (↑) *ᵥ x) *ᵥ g.map (↑) *ᵥ v = g.map (↑) *ᵥ M.rep ℂ x *ᵥ v)
    (pairing : ∀ v v',
      M'.pairing ℂ (g.map (↑) *ᵥ v) (g.map (↑) *ᵥ v') = c.map (↑) *ᵥ M.pairing ℂ v v') :
    M.Hom M' where
  complex :=
    { toFun a := .mk a.t (γ.map (↑) *ᵥ a.x) (g.map (↑) *ᵥ a.v) (c.map (↑) *ᵥ a.s)
      map_add' a b := by ext1 <;> simp [mulVec_add]
      map_smul' z a := by ext1 <;> simp [mulVec_smul]
      map_lie' {a b} := by
        have lie : M.pure.IsHom M'.pure.toLieLattice (γ.map ((↑) : ℤ → ℂ)) :=
          pure.isHom.map Complex.ofRealHom
        ext1 <;> simp [lie.mulVec_lie, rep, pairing, mulVec_add, mulVec_sub, mulVec_smul,
          -mulVec_mulVec] }
  matrix := fromBlocks 1 0 0 (fromBlocks γ 0 0 (fromBlocks g 0 0 c))
  toFun p := .mk (γ.map (↑) *ᵥ p.y) (g.map (↑) *ᵥ p.v) (c.map (↑) *ᵥ p.s)
  matrix_mulVec a := by
    simp [fromBlocks_map, fromBlocks_mulVec]
    rfl
  mapsTo _ hp := pure.mapsTo hp
  μ_toFun p := by
    ext1 <;> simp [Point.μ, ofReal_comp_rep_mulVec, ofReal_comp_pairing,
      ofReal_comp_intCast_mulVec, rep, pairing, mulVec_add, mulVec_smul, mulVec_neg, -mulVec_mulVec]

end Hom

/-- An automorphism of `M`, viewed as a morphism from `M` to itself. -/
def Aut.toHom (a : M.Aut) : M.Hom M where
  complex := ⟨(M.adjointRep ℂ a).mulVecLin, adjointRep_mulVec_lie _ _ _⟩
  matrix := M.adjointRep ℤ a
  toFun := (a • ·)
  matrix_mulVec c := congr($(map_adjointRep a) *ᵥ c)
  mapsTo p := (a.smul_mem_domain_iff p).2
  μ_toFun := a.μ_smul

end PolarizedMixedDatum

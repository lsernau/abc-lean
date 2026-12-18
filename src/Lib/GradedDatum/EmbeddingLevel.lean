import Lib.GradedDatum.Leaf
import Lib.Hermitian.Datum.ExtensionAut
import Lib.MixedDomain.Model.Tower
import Lib.MixedDomain.Reduction.Basic

/-!
# Arithmetic groups under an embedding of mixed Shimura data

This file compares the congruence subgroups of a mixed Shimura datum `D` and of the *ambient* datum,
of Siegel type times a pure factor, into which an embedding `e` maps it. Here `𝒯` is a projective
model, by theta functions, of an ambient mixed Shimura variety with arithmetic group `𝒯.Γ`.
*Level* `N` means congruent to `1` modulo `N`. Let `Λ` be the map from the Lie algebra
`P = P₀ ⊕ P₁ ⊕ P₂` of `D` to the ambient one. An ambient automorphism `a` *restricts* to `γ` if
`Λ γ = a Λ`, `γ` is trivial on the kernel of `Λ`, and `a` fixes `w' - Λ w`, where `w` and `w'` are
the two grading elements (`RestrictsTo`, in `Lib.GradedDatum.Leaf`); then `e γ = a e` on the domain.

The main result is `SizeLE.exists_restrictsTo`. Let `e` have depth `N > 0` (`IsDeep`), and let the
level of `𝒯` be sufficiently divisible, in terms of `N` and the size of `e`. If `a ∈ 𝒯.Γ` maps
one point of the image of the domain (the *leaf*) into the leaf, then it restricts to an
automorphism of `D` of level `N`. Conversely, under a congruence condition on `𝒯.Γ` (the
hypothesis `pairs`), all elements of an explicit congruence subgroup for `D` arise so
(`SizeLE.exists_restrictsTo_of_mem_level`). `New.Mixed` uses this for an algebraic model of `D`.

On both sides an automorphism is a translation times a graded one. The translation by `Λ x`
restricts to `exp (ad x)`, which has level `N` if `e` has depth `N`. Let `ψ` be the inverse of `Λ`
modulo its kernel. If `a` of deep level moves one point of the leaf into it, its graded part `a₀`
keeps the image of `Λ`, by Minkowski's lemma, so restricts to `1 + ψ (a₀ - 1) Λ`. A `γ` of deep
level acts on the spaces that define the ambient datum, and trivially on the kernel, a compact
factor.

Reference: Borel, Introduction aux groupes arithmétiques, 1969, 7.13; Deligne, Travaux de Shimura,
1971, 1.15 (rigidity); Pink, Arithmetical compactification of mixed Shimura varieties, 1990.
-/

open Matrix PolarizedMixedDatum Set LieLattice

namespace GradedShimuraDatum

variable {n N L s b : ℕ} {D : GradedShimuraDatum n} {γ : D.aut}

/-! ### Congruence subgroups -/

/-- For an integral vector `y` in the radical `P₁ ⊕ P₂`, the exponential `exp (ad (2 y))` is an
integral automorphism `η`, and its power `η ^ N = exp (ad (2 N y))` has level `N`. The factor `2`
clears the denominator of the quadratic term of the exponential. -/
theorem exists_pow_eq_innerAut {y : Fin n → ℤ} (hy : (↑) ∘ y ∈ D.unipotentRadicalOf ℝ) :
    ∃ η : D.aut, η ^ N ∈ D.level N ∧
      (η ^ N).1.1.map (↑) = D.innerAut ℝ ((2 * N : ℝ) • (↑) ∘ y) := by
  -- The exponential of `2 k y` is an integer matrix `E k`, which is `1` modulo `k`.
  let f := (Int.castRingHom ℝ).mapMatrix (m := Fin n)
  let E (k : ℤ) := 1 + k • (2 • D.ad ℤ y + (2 * k) • D.ad ℤ y ^ 2)
  have E_eq (k) : f (E k) = D.innerAut ℝ ((2 * k : ℝ) • (↑) ∘ y) := by
    have ad_eq : f (D.ad ℤ y) = D.ad ℝ ((↑) ∘ y) := D.map_ad y (Int.castRingHom ℝ)
    rw [innerAut_eq_of_mem_unipotentRadicalOf (Submodule.smul_mem _ _ hy), map_smul, smul_pow]
    simp only [E, map_add, map_one, map_zsmul, map_nsmul, map_pow, ad_eq]
    module
  -- These matrices form a one-parameter group `φ`. Take `η = φ 1`.
  have E_add (k l) : E (k + l) = E k * E l := map_injective (Int.cast_injective (α := ℝ)) <|
    show f _ = f _ by
      simp [-RingHom.mapMatrix_apply, E_eq, mul_add, add_smul, innerAut_add_of_commute]
  let φ : AddChar ℤ (Matrix _ _ ℤ) := ⟨E, by simp [E], E_add⟩
  let η := (φ.val_isUnit 1).unit
  have aut : D.IsRealAut (f (E 1)) :=
    E_eq 1 ▸ isRealAut_innerAut_of_mem_unipotentRadicalOf (Submodule.smul_mem _ _ hy)
  have power : (η ^ N).1 = E N := by simpa using! (φ.map_nsmul_eq_pow N 1).symm
  exact ⟨⟨η, aut⟩, map_zmod_eq_one_iff.2 ⟨_, power⟩, power ▸ E_eq N⟩

namespace Embedding

variable {e : D.Embedding} {σ : GrowthScale} {a : e.ambientDatum.Aut} {μ ν : Fin n → ℂ}

/-! ### Restriction -/

/-- **Restriction of translations.** Let `e` have depth `N` (`IsDeep`), and let the integral ambient
translation by `(4 l, m)` map one point of the image of `e` into this image. Then `Λ`
intertwines this translation with `exp (ad x)` for some `x ∈ P₁ ⊕ P₂` (`RestrictsTo`). Moreover
`exp (ad x)` is `1` modulo `N`, and it is the `N`-th power of an integral automorphism `η`. -/
theorem exists_restrictsTo_translation (deep : e.IsDeep N) {l m} (hμ : μ ∈ D.domain)
    (hν : ν ∈ D.domain) (moved : e.ambientDatum.intTranslation l m • e μ = e ν) :
    ∃ η : D.aut, η ^ N ∈ D.level N ∧
      (∃ x ∈ D.unipotentRadicalOf ℝ, (η ^ N).1.1.map (↑) = D.innerAut ℝ x) ∧
        e.RestrictsTo (e.ambientDatum.intTranslation l m) ((η ^ N) • ·) := by
  -- The vector `(4 l, m)` is the image of some `z`, so of its component `x` in `P₁ ⊕ P₂`.
  have mem : LieAlg.mk 0 0 (Complex.ofReal ∘ ((4 : ℝ) • (↑) ∘ l)) ((↑) ∘ m) ∈
      e.imageAlgebra.complexSpan :=
    mk_mem_complexSpan_of_translate_mem (e.toFun_mem_specialSubdomain_imageAlgebra hμ)
      (intTranslation_smul l m _ ▸ moved ▸ e.toFun_mem_specialSubdomain_imageAlgebra hν)
  obtain ⟨z, lift⟩ := exists_hom_eq (Submodule.re_comp_mem_realSpan mem) rfl
  let x := D.proj ℝ 1 *ᵥ z + D.proj ℝ 2 *ᵥ z
  have hx : x ∈ D.unipotentRadicalOf ℝ :=
    add_mem_radical (proj_mulVec_mem 1 z) (proj_mulVec_mem 2 z)
  have image : e.hom ℝ x = .mk 0 0 ((4 : ℝ) • (↑) ∘ l) ((↑) ∘ m) := by
    rw [e.hom_add_of_mem (proj_mulVec_mem 1 z) (proj_mulVec_mem 2 z), v_hom_proj, s_hom_proj, lift]
    ext <;> simp
  -- As the image is integral, `x = 2 N y` with `y` integral.
  obtain ⟨y, hy, x_eq⟩ := deep x hx ((4 • l) ∘ powerSummand (.inl none)) m
    (by simp [← v_hom_inl, image, funext_iff]) congr(($image).s)
  obtain ⟨η, level, power⟩ := exists_pow_eq_innerAut (N := N) hy
  rw [← x_eq] at power
  refine ⟨η, level, ⟨_, hx, power⟩, ?_⟩
  simpa only [← power] using! e.restrictsTo_translation hx congr(($image).v) congr(($image).s)

variable {𝒯 : e.ambientDatum.ThetaTower}

section Restriction

variable (hσ : σ.Absorbs id) (size : e.SizeLE (σ s)) (pos : 0 < N) (hN : N ≤ σ s)
  (multiple : (σ (s + 400)).factorial ∣ 𝒯.pureTower.M.val) (ha : a ∈ 𝒯.Γ) (hμ : μ ∈ D.domain)
  (hν : ν ∈ D.domain) (moved : a • e μ = e ν)
include hσ size pos hN multiple ha hμ hν moved

omit pos hN in
/-- **Rigidity of the leaf.** Let the ambient automorphism `a`, in the arithmetic group `𝒯.Γ`, map
one point of the image of the domain of `D` into this image. Then the linear part of `a` (its action
without the translation) maps the complex span of `e.imageAlgebra`, which is spanned by the image of
the Lie algebra of `D` and the ambient grading element, into itself, if the level of `𝒯.Γ` is
divisible enough: the term `σ s` of a rapidly increasing sequence bounds the dimensions and entries
of the matrices of `e`, and `(σ (s + 400))!` divides the level. -/
theorem SizeLE.linearPart_preserves_imageAlgebra {c} (hc : c ∈ e.imageAlgebra.complexSpan) :
    a.linearMatrix ℂ *ᵥ c ∈ e.imageAlgebra.complexSpan := by
  -- The image algebra `U` contains `w'`, so it is the sum of its graded parts.
  let U := e.imageAlgebra
  have parts {c : e.ambientDatum.LieAlg ℂ} : c ∈ U.complexSpan ↔
      c.x ∈ (PolarizedMixedDatum.purePart U).complexSpan ∧
      c.v ∈ (abelianPart U).complexSpan ∧ c.s ∈ (toricPart U).complexSpan := by
    simpa using expAd_mem_complexSpan_iff (l := 0) (m := 0) (a := c)
      (by simpa using e.weight_mem_imageAlgebraSpan)
  obtain ⟨x_mem, v_mem, s_mem⟩ := parts.1 hc
  -- The projections onto the parts in `𝔢` and `V` have small denominators.
  have spanned : U.SpanSizeLE (σ (s + 50)) := size.spanSizeLE_imageAlgebra hσ
  have ambient : e.ambientDatum.SizeLE (σ.dim (s + 50)) := size.datum.mono (by small)
  have pure_den :
      ((e.ambientDatum.pure.killing ℚ).orthogonalProj (PolarizedMixedDatum.purePart U)).den ≤
      σ (s + 70) := ambient.den_purePart_le spanned
  have abelian_den : ((J _ ℚ).orthogonalProj (abelianPart U)).den ≤ σ (s + 70) :=
    ambient.den_abelianPart_le spanned
  -- For such a denominator `d`, the matrices `γ` and `g` of `a` are `1` modulo `3 d²`.
  have level {d : ℕ} (pos : 0 < d) (small : d ≤ σ (s + 70)) :
      a.γ.1.1.map ((↑) : ℤ → ZMod (3 * d ^ 2)) = 1 ∧ a.g.1.map ((↑) : ℤ → ZMod (3 * d ^ 2)) = 1 :=
    ThetaTower.map_γ_eq_one_and_map_g_eq_one ha <|
      (Nat.dvd_factorial (by positivity) (by small)).trans multiple
  -- The projections are orthogonal for the Hodge forms at both points, between which `γ` and `g`
  -- are isometries. Rigidity of isometries that are `1` modulo `3 d²` applies.
  have source : IsNormalizedBy U (e μ) := e.isNormalizedBy_imageAlgebra hμ
  have target : IsNormalizedBy U (a • e μ) := moved ▸ e.isNormalizedBy_imageAlgebra hν
  have γ_mem : a.γ.1.1.map (↑) *ᵥ LieAlg.x c ∈ (PolarizedMixedDatum.purePart U).complexSpan :=
    source.purePart.sharesOrthogonalComplement.mulVec_mem_of_isometry
      target.purePart.sharesOrthogonalComplement
      (isometry := a.isRealAut.isHom.transpose_mul_hodgeForm_mul a.isRealAut.isUnit)
      (level (den_pos _) pure_den).1 x_mem
  have g_mem : a.g.1.map (↑) *ᵥ LieAlg.v c ∈ (abelianPart U).complexSpan :=
    source.isAbelianSubspace_abelianPart.sharesOrthogonalComplement.mulVec_mem_of_isometry
      target.isAbelianSubspace_abelianPart.sharesOrthogonalComplement
      (g := (SymplecticGroup.isUnit a.g).unit) (isometry := a.fibreHodgeForm_equivariant (e μ).y)
      (level (den_pos _) abelian_den).2 v_mem
  -- The linear part acts by `γ` on `𝔢` and by `g` on `V`, and fixes `W`.
  rw [Aut.linearMatrix_mulVec, parts]
  exact ⟨γ_mem, g_mem, s_mem⟩

/-- **Restriction of linear parts.** Let `a ∈ 𝒯.Γ` map one point of the image of `e` into this
image. Let the term `σ s` of a rapidly increasing sequence bound `N > 0` and the entries of the
matrices of `e`, and let `(σ (s + 400))!`, a crude multiple of all denominators, divide the level
of `𝒯.Γ`. Then the linear part of `a` restricts to an integer matrix `A` that is congruent to `1`
modulo `N`. -/
theorem SizeLE.exists_restrictsTo_linearPart : ∃ A : Matrix _ _ ℤ, A.map ((↑) : ℤ → ZMod N) = 1 ∧
    e.RestrictsTo a.linearPart (A.map (↑)).mulVec := by
  -- The linear part `a₀` keeps the image of `Λ` by rigidity, and it is `1` modulo all small
  -- numbers. So it restricts to `1 + ψ (a₀ - 1) Λ`, which is `1` modulo `N`.
  let a₀ := a.linearMatrix ℂ
  have keeps (x) : a₀ *ᵥ e.hom ℂ x ∈ e.imageAlgebra.complexSpan :=
    size.linearPart_preserves_imageAlgebra hσ multiple ha hμ hν moved (e.hom_mem_imageAlgebraSpan x)
  -- The factorial clears the denominators of `Λ` and of the map back `ψ`. So `ψ a₀ Λ = ψ Λ + N B`.
  obtain ⟨γ_level, g_level⟩ := ThetaTower.map_γ_eq_one_and_map_g_eq_one
    (L := N * (2 ^ σ s).factorial ^ 2) ha <|
    (Nat.dvd_factorial (by positivity) (by small)).trans multiple
  have congruent : (a.linearMatrix ℤ).map ((↑) : ℤ → ZMod (N * (2 ^ σ s).factorial ^ 2)) = 1 := by
    rw [a.map_linearMatrix]
    simp [Aut.linearMatrix, γ_level, g_level]
  obtain ⟨B, B_eq⟩ :=
    exists_mul_mul_eq_add_smul size.mapBackMatrix.den_dvd size.matrix.den_dvd congruent
  -- So `1 + N B` moves `x` by `ψ (d x)`, where `d x = a₀ (Λ x) - Λ x` has no component along `w'`.
  let d (x) : e.ambientDatum.LieAlg ℂ := a₀ *ᵥ e.hom ℂ x - e.hom ℂ x
  have mem (x) : d x ∈ e.imageAlgebra.complexSpan :=
    sub_mem (keeps x) (e.hom_mem_imageAlgebraSpan x)
  have t_eq (x) : (d x).t = 0 := by simp [d, a₀, Aut.linearMatrix_mulVec]
  have formula (x) : (1 + N • B).map (↑) *ᵥ x = x + e.mapBack ℂ (d x) := by
    simp [d, a₀, ← a.map_linearMatrix (R := ℂ), mapBack, hom, ← Matrix.mul_assoc, B_eq,
      map_mul_ratCast, map_one_add_nsmul, add_mulVec, smul_mulVec, mulVec_sub, -nsmul_eq_mul]
  -- On such vectors of the image algebra `Λ ψ = 1` and `κ ψ = 0`.
  refine ⟨1 + N • B, map_zmod_eq_one_iff.2 ⟨B, rfl⟩,
    e.restrictsTo_linearPart (fun x => ?_) fun x => ?_⟩
  · rw [formula, map_add, hom_mapBack (mem x) (t_eq x), add_sub_cancel]
  · rw [formula, mulVec_add, kernel_mulVec_mapBack (mem x), add_zero]

/-- **Restriction of ambient automorphisms.** If `a` in the ambient arithmetic group `𝒯.Γ` maps one
point of the image of `e` into that image, it restricts to an integral automorphism `γ ≡ 1` modulo
`N`. Here `e` has depth `N > 0`, and `σ s`, a term of a rapidly increasing sequence, bounds `N` and
the dimensions and heights of `e`. The factorial `(σ (s + 400))!` divides the level of `𝒯`;
this crude bound forces `a` to preserve the whole image. -/
theorem SizeLE.exists_restrictsTo (deep : e.IsDeep N) :
    ∃ γ ∈ D.level N, e.RestrictsTo a (γ • ·) := by
  -- The linear parts of `a` and `a⁻¹` restrict to matrices of level `N`, so to an automorphism `γ`
  -- and its inverse.
  obtain ⟨A, congruent, linear⟩ :=
    size.exists_restrictsTo_linearPart hσ pos hN multiple ha hμ hν moved
  obtain ⟨A', -, linear'⟩ := size.exists_restrictsTo_linearPart hσ pos hN multiple (inv_mem ha)
    hν hμ (inv_smul_eq_iff.2 moved.symm)
  have product : e.RestrictsTo 1 ((A * A').map (↑)).mulVec := by
    simpa [← map_mul] using linear.mul linear' (by simp [map_mul_intCast])
  obtain ⟨γ, rfl⟩ : IsUnit A := .of_mul_eq_one A' (product.matrix_eq (by constructor <;> simp))
  have aut : γ ∈ D.aut := RestrictsTo.mem_aut linear
  -- So the translation part moves `e (γ μ)` to `e ν`, and restricts to some `η ^ N`.
  have split := a.eq_intTranslation_mul_linearPart
  obtain ⟨η, level, -, translation⟩ :=
    exists_restrictsTo_translation deep (act_mem_domain ⟨γ, aut⟩ hμ) hν
      (by rwa [Subgroup.smul_def, int_smul_def, linear.toFun_apply hμ, ← mul_smul, ← split])
  refine ⟨η ^ N * ⟨γ, aut⟩, mul_mem level congruent, ?_⟩
  rw [split]
  exact translation.mul linear fun _ => (mul_smul ..) ..

end Restriction

/-! ### Extension -/

/-- Let the hermitian factor `S` have size at most `b`, a bound for the heights of its matrices. Its
projection `π` intertwines an automorphism `γ` of level `L ((2 ^ b)!)²` with an integral
automorphism of `S` of level `L`. Here `L ≠ 1`, so that the determinant of the matrix induced on
`S`, which is `1` modulo `L`, is nonzero. -/
theorem _root_.GradedShimuraDatum.HermitianFactor.SizeLE.exists_aut {S : D.HermitianFactor}
    (size : S.SizeLE b) (ne : L ≠ 1) (hγ : γ ∈ D.level (L * (2 ^ b).factorial ^ 2)) :
    ∃ ε ∈ S.datum.congruenceSubgroup L, ε.1.1.map ((↑) : ℤ → ℝ) * S.π.map ((↑) : ℚ → ℝ) =
      S.π.map ((↑) : ℚ → ℝ) * γ.1.1.map ((↑) : ℤ → ℝ) := by
  -- The block `A = p g f` of `γ` on the factor is `1` modulo `L`, hence invertible.
  set p := S.π.map ((↑) : ℚ → ℝ)
  let f := S.φ.map ((↑) : ℚ → ℝ)
  set g := γ.1.1.map ((↑) : ℤ → ℝ)
  obtain ⟨B, B_eq⟩ := exists_mul_mul_eq_add_smul size.π.den_dvd size.φ.den_dvd hγ
  let A := (1 + L • B).map ((↑) : ℤ → ℝ)
  have block : A = p * g * f := by
    simpa [A, S.isDirectFactor.mul_eq_one, map_one_add_nsmul, -nsmul_eq_mul]
      using! (B_eq ℝ).symm
  have := ZMod.nontrivial_iff.2 ne
  have det_eq : ((1 + L • B).det : ZMod L) = 1 := by
    rw [Int.cast_det, map_zmod_eq_one_iff.2 ⟨B, rfl⟩, det_one]
  have unit : IsUnit A := isUnit_map_intCast ℝ fun zero => by simp [zero, -nsmul_eq_mul] at det_eq
  -- It is a homomorphism, and `A p = p g`: the images of a vector under both maps have the same
  -- brackets with the image of `A`, and there is no centre.
  let T := S.datum
  have real : D.IsDirectFactor T.toLieLattice p f := S.isDirectFactor.map (Rat.castHom ℝ)
  have hom : D.IsHom T.toLieLattice (p * g) := real.isHom.mul γ.2.isHom
  have endo : T.IsEndomorphism A := block ▸ hom.mul real.isHom_inclusion
  have factor : A * p = p * g := ext_iff_mulVec.2 fun x => by
    refine T.isKilling.ad_injective ℝ (unit.mul_left_injective ?_)
    calc T.ad ℝ ((A * p) *ᵥ x) * A = p * g * (f * T.ad ℝ (p *ᵥ x)) := by
          rw [← mulVec_mulVec, ← endo, block, Matrix.mul_assoc]
      _ = p * g * (D.ad ℝ x * f) := by rw [real.ad_mul]
      _ = T.ad ℝ ((p * g) *ᵥ x) * A := by rw [← Matrix.mul_assoc, hom, block, Matrix.mul_assoc]
  -- The projection of the pure part of `μ` is `-p (im μ)`, which `A` maps to that of `γ μ`. So `A`
  -- is an automorphism `ε` of `S`.
  have aut : T.IsRealAut A := by
    refine HermitianDatum.isRealAut_of_mulVec_mem ⟨unit, endo⟩ (S.mapsTo _ basePoint_mem) ?_
    have moved := S.mapsTo _ (IsRealAut.mulVec_mem_domain γ.2 basePoint_mem)
    simp only [purePart, mulVec_neg, S.mulVec_proj_zero, im_comp_map_ofReal_mulVec] at moved ⊢
    rwa [mulVec_mulVec, factor, ← mulVec_mulVec]
  obtain ⟨ε, ε_mem, ε_eq⟩ := aut.exists_mem_congruenceSubgroup (map_one_add_nsmul ..)
  exact ⟨ε, ε_mem, ε_eq ▸ factor⟩

/-- **Automorphisms of deep level act trivially on the kernel** of the map `Λ = e.hom` of Lie
algebras, a compact factor of `P`: we have `κ γ = κ` for the projection `κ` onto it, if `γ` has
level `4 ((2 ^ b)!)²` (Minkowski's lemma needs level at least `3`). The term `σ s` of a rapidly
increasing sequence (`hσ`) bounds the dimension and heights of `D`, so `b = σ (s + 211)` bounds
those of a basis of the kernel. -/
theorem kernelProj_mul_eq_of_level (hσ : σ.Absorbs id) (small : D.SizeLE (σ s))
    (hγ : γ ∈ D.level (4 * (2 ^ σ (s + 211)).factorial ^ 2)) :
    e.kernelProj.map (↑) * γ.1.1.map (↑) = e.kernelProj.map ((↑) : ℚ → ℝ) := by
  -- The kernel is a hermitian factor `S`, on which `γ` acts as some `ε` of level `4`. The base
  -- point projects to `0`, which `ε` fixes; so `ε = 1`.
  obtain ⟨S, retract, size⟩ := e.isPureIdeal_ker.exists_hermitianFactor hσ small
  obtain ⟨ε, hε, acts⟩ := size.exists_aut (by omega) hγ
  have κ_eq : e.kernelProj = S.φ * S.π := retract.mul_eq_proj.symm
  have zero : S.π.map (↑) *ᵥ D.purePart D.basePoint = 0 := by
    simpa [κ_eq, ← map_mul_ratCast, ← Matrix.mul_assoc, retract.mul_eq_one] using
      congr(S.π.map (↑) *ᵥ $(e.kernel_mulVec_purePart basePoint_mem))
  obtain rfl : ε = 1 :=
    S.datum.eq_one_of_act_eq (by omega) hε (S.mapsTo _ basePoint_mem) (by rw [zero, smul_zero])
  simp [κ_eq, map_mul_ratCast, Matrix.mul_assoc, ← acts]

section Extension

variable {g : Matrix (Fin n) (Fin n) ℝ} (graded : D.IsGradedAut g)
include graded

/-- In degree zero the Lie algebra of the ambient Heisenberg datum is the sum of the line of its
grading element and `𝔰𝔭(H) ⊕ (𝔰 ⊗ F)` (see
`Embedding`), where `H` is a symplectic sum of copies of the part `P₁` of degree one of `P`, and `𝔰`
is the pure factor of `P`. Let the graded automorphism `g` act on `H` as the integral symplectic
matrix `δ`, on `𝔰` as the integral automorphism `ε`, and trivially on the kernel of `e.hom`. Then
the ambient automorphism that acts by `δ` and `ε ⊗ 1` restricts to `g`. -/
theorem restrictsTo_heisenberg {δ : symplecticGroup (Fin e.g) ℤ} {ε : e.factor.datum.aut}
    (siegel : e.diagonalAction ℝ g = δ.1.map (↑))
    (factor : ε.1.1.map ((↑) : ℤ → ℝ) * e.factor.π.map ((↑) : ℚ → ℝ) =
      e.factor.π.map ((↑) : ℚ → ℝ) * g)
    (kernel : e.kernelProj.map (↑) * g = e.kernelProj.map (↑)) :
    e.RestrictsTo ((universalFamilyAut δ (e.extension.extendAut ε)).heisenberg _)
      (g.map (↑)).mulVec := by
  -- Compare the components of `Λ (g x)` and `a (Λ x)` for real `x`. On `𝔰_F` both act by `ε ⊗ 1`,
  -- and on `𝔰𝔭(H)` by conjugation with `δ`.
  set ε' := e.extension.extendAut ε
  set a : e.ambientDatum.Aut := (universalFamilyAut δ ε').heisenberg _
  have diagonal (y) : e.extension.diagonalPoint (ε • y) = ε' • e.extension.diagonalPoint y := by
    rw [HermitianDatum.aut_smul_def, ← e.extension.tensorOne_mulVec_diagonalPoint]
    exact congr($(map_tensorOne Int.cast_zero) *ᵥ _).symm
  have conj (x) : Siegel.symplecticAut δ • Siegel.ofMatrix (e.rep ℝ x) =
      Siegel.ofMatrix (e.rep ℝ (g *ᵥ x)) :=
    Siegel.map_conjMatrix_mulVec <| by
      rw [Siegel.toMatrix_ofMatrix (e.rep_mem_sp _), ← siegel, e.diagonalAction_mul_rep graded]
  have x_eq (x) : (e.hom ℝ (g *ᵥ x)).x = a.γ.1.1.map (↑) *ᵥ (e.hom ℝ x).x := by
    rw [x_hom, x_hom, ← conj, mulVec_mulVec x, ← factor, ← mulVec_mulVec]
    exact (congrArg _ (diagonal _)).trans
      (HermitianDatum.prodAut_smul_append (Siegel.symplecticAut δ) ε').symm
  -- In degree one both act by `δ` on each copy of `H`, and in degree two both act trivially.
  have v_eq (x) : (e.hom ℝ (g *ᵥ x)).v = a.g.1.map (↑) *ᵥ (e.hom ℝ x).v := by
    rw [← v_hom_proj, graded.proj_mulVec_mulVec, v_hom_mulVec, siegel,
      ← map_tensorOne Int.cast_zero]
    rfl
  have s_eq (x) : (e.hom ℝ (g *ᵥ x)).s = (e.hom ℝ x).s := by
    rw [← s_hom_proj, graded.proj_mulVec_mulVec, graded.mulVec_eq _ (proj_mulVec_mem 2 x),
      s_hom_proj]
  let Λ := e.matrix.map ((↑) : ℚ → ℝ)
  have real : Λ * g = a.linearMatrix ℝ * Λ := ext_iff_mulVec.2 fun x => by
    simp only [← mulVec_mulVec, Aut.linearMatrix_mulVec]
    exact LieAlg.ext (graded.gradingCoeff_dotProduct x) (x_eq x) (v_eq x) (s_eq x)
  -- This identity of real matrices holds over `ℂ`, and `a` is its own linear part.
  let Λ' := e.matrix.map ((↑) : ℚ → ℂ)
  have complex : Λ' * g.map Complex.ofReal = a.linearMatrix ℂ * Λ' := by
    simpa [Λ, map_ofReal_mul, Aut.linearMatrix, fromBlocks_map, Function.comp_def]
      using congr(($real).map Complex.ofReal)
  refine e.restrictsTo_linearPart (a := a) (fun x => ?_) fun x => ?_
  · simpa [hom] using congr($complex *ᵥ x)
  · simpa [map_ofReal_mul, Function.comp_def] using congr(($kernel).map Complex.ofReal *ᵥ x)

variable (size : e.SizeLE b) {x : Fin n → ℝ} (hx : x ∈ D.unipotentRadicalOf ℝ)
  (levi : γ.1.1.map (↑) = D.innerAut ℝ x * g)
include size hx levi

/-- Let `b` bound the dimensions and heights of `e`, so that `(2 ^ b)!` clears its denominators. The
graded part `g` of an integral automorphism `γ = exp (ad x) g` of level `L ((2 ^ b)!)²` acts on `H`
by an integral symplectic matrix of level `L`. -/
theorem SizeLE.exists_diagonalAction_eq (hγ : γ ∈ D.level (L * (2 ^ b).factorial ^ 2)) :
    ∃ δ ∈ symplecticGroup.congruenceSubgroup (Fin e.g) L, e.diagonalAction ℝ g = δ.1.map (↑) := by
  -- It acts as `γ` does. Let `R` be the symplectic basis and `C` its coordinates, so that
  -- `C R = 1`. Clearing denominators gives `C (γ ⊗ 1) R = 1 + L B`.
  have level : γ.1.1.map ((↑) : ℤ → ZMod (L * (2 ^ b).factorial ^ 2)) = 1 := hγ
  obtain ⟨B, B_eq⟩ := exists_mul_mul_eq_add_smul size.coords.den_dvd size.basis.den_dvd (L := L)
    (u := blockDiagonal fun _ => γ.1.1) (by simp [blockDiagonal_map, level, ← Pi.one_def])
  have eq := calc e.diagonalAction ℝ g
    _ = e.diagonalAction ℝ (γ.1.1.map (↑)) := by
      rw [levi, ← e.diagonalAction_mul (graded.commute_proj 1), e.diagonalAction_innerAut hx,
        one_mul]
    _ = (1 + L • B).map (↑) := by
      simpa [map_one_add_nsmul, e.coords_mul_basis, blockDiagonal_map, -nsmul_eq_mul] using! B_eq ℝ
  -- This matrix is symplectic, since `g` is an automorphism that fixes `P₂`.
  have real := e.diagonalAction_mem_symplecticGroup graded
  have integral : 1 + L • B ∈ symplecticGroup (Fin e.g) ℤ := by
    rw [SymplecticGroup.mem_iff] at real ⊢
    apply map_injective (Int.cast_injective (α := ℝ))
    simpa only [map_mul_intCast, transpose_map, map_intCast_J, ← eq] using real
  exact ⟨⟨_, integral⟩, map_zmod_eq_one_iff.2 ⟨B, rfl⟩, eq⟩

/-- Let `b` bound the heights of `e`. Let the integral automorphism `γ` have level `4 ((2 ^ b)!)²`,
and write `γ = exp (ad x) g` with `x ∈ P₁ ⊕ P₂` and `g` an automorphism that fixes `w`. Then
`exp (ad x)` is the restriction of an integral ambient translation. -/
theorem SizeLE.exists_restrictsTo_innerAut (hγ : γ ∈ D.level (4 * (2 ^ b).factorial ^ 2)) :
    ∃ l m, e.RestrictsTo (e.ambientDatum.intTranslation l m) ((D.innerAut ℝ x).map (↑)).mulVec := by
  -- Clearing the denominators of `Λ` and of the column `w` gives `Λ γ w = Λ w + 4 B`, where `B` is
  -- an integer matrix with the one column `c`.
  have column : (replicateCol Unit D.w).RatSizeLE b := fun i _ => size.heightLE i
  obtain ⟨B, B_eq⟩ := exists_mul_mul_eq_add_smul size.matrix.den_dvd column.den_dvd hγ
  let c : e.ambientDatum.LieAlg ℤ := B.col ()
  set w := D.gradingElement ℝ
  have integral : e.hom ℝ (γ.1.1.map (↑) *ᵥ w) = e.hom ℝ w + (4 : ℝ) • (↑) ∘ c := by
    simpa [Matrix.mul_assoc, map_mul_ratCast] using! congr($(B_eq ℝ).col ())
  -- Let `Λ x = (v, s)`. Its exponential maps `w' = Λ w + δ` to `Λ (γ w) + δ = w' + 4 c`, and also
  -- to `w' - (v, 2 s)`. So `v = -4 c.v` and `s = -2 c.s`.
  have moved : e.ambientDatum.expAd (e.hom ℝ x).v (e.hom ℝ x).s (.mk 1 0 0 0) =
      .mk 1 0 0 0 + (4 : ℝ) • (↑) ∘ c := by
    rw [levi, ← mulVec_mulVec, graded.mulVec_w, e.hom_innerAut hx] at integral
    rw [← hom_add_shift, map_add, e.expAd_shift hx, integral, add_right_comm]
  have v_eq : (e.hom ℝ x).v = (4 : ℝ) • (↑) ∘ (-c.v) := by
    simpa [funext_iff, neg_eq_iff_eq_neg] using congr(($moved).v)
  have s_eq : (e.hom ℝ x).s = (↑) ∘ (-2 • c.s) := funext fun o => by
    have twice : 2 * (e.hom ℝ x).s o = -(4 * c.s o) := by
      simpa [neg_eq_iff_eq_neg] using congr(($moved).s o)
    linear_combination (norm := (simp; ring)) twice / 2
  exact ⟨_, _, e.restrictsTo_translation hx v_eq s_eq⟩

end Extension

/-- **Extension of automorphisms.** Let the term `σ s` of a rapidly increasing sequence (`hσ`) bound
the dimensions and heights of `e`, and let `b = σ (s + 211)`. In degree zero the ambient Lie algebra
is `𝔰𝔭(H) ⊕ (𝔰 ⊗ F)` plus the line of the grading element; let `𝒯.Γ` contain the automorphisms
defined by the pairs of elements of level
`L` of `Sp(H)` and `Aut (𝔰 ⊗ F)`, for a multiple `L` of `4`. Then every `γ` of level
`L ((2 ^ b)!)²`, where the factorial clears all denominators, is a restriction (`RestrictsTo`) of an
element of `𝒯.Γ`. -/
theorem SizeLE.exists_restrictsTo_of_mem_level (small : e.SizeLE (σ s)) (hσ : σ.Absorbs id)
    (dvd : 4 ∣ L)
    (pairs : ∀ δ ∈ symplecticGroup.congruenceSubgroup (Fin e.g) L,
      ∀ ε ∈ e.extension.datum.congruenceSubgroup L, (universalFamilyAut δ ε).heisenberg _ ∈ 𝒯.Γ)
    (hγ : γ ∈ D.level (L * (2 ^ σ (s + 211)).factorial ^ 2)) :
    ∃ a ∈ 𝒯.Γ, e.RestrictsTo a (γ • ·) := by
  -- Write `γ = exp (ad x) g` with `g` graded. Both factors are restrictions. The matrices `δ`, `ε`
  -- by which `g` acts have level `L`. The kernel and the translation need level `4`.
  have size : e.SizeLE (σ (s + 211)) := small.mono (by small)
  obtain ⟨x, hx, g, graded, levi⟩ := IsRealAut.exists_eq_innerAut_mul (a := γ.1.1.map (↑)) γ.2
  obtain ⟨δ, hδ, siegel⟩ := size.exists_diagonalAction_eq graded hx levi hγ
  obtain ⟨ε, hε, factor⟩ := size.factor.exists_aut (by omega) hγ
  have four : γ ∈ D.level (4 * (2 ^ σ (s + 211)).factorial ^ 2) :=
    MonoidHom.congruenceSubgroup_anti (mul_dvd_mul_right dvd _) hγ
  have kernel := e.kernelProj_mul_eq_of_level hσ small.source four
  -- A homomorphism `M` that vanishes on `w` does not see `exp (ad x)`. So `g` acts as `γ` does on
  -- the pure factor and on the kernel.
  have same {m} {T : LieLattice m} {M : Matrix _ _ ℝ} (hom : D.IsHom T M)
      (w_eq : M *ᵥ D.gradingElement ℝ = 0) : M * γ.1.1.map ((↑) : ℤ → ℝ) = M * g := by
    rw [levi, ← Matrix.mul_assoc, mul_innerAut_of_isHom hx hom w_eq]
  rw [same e.factor.isHom_map e.factor.map_mulVec_w] at factor
  rw [same e.isEndomorphism_kernel e.kernel_mulVec_w] at kernel
  obtain ⟨l, m, translation⟩ := size.exists_restrictsTo_innerAut graded hx levi four
  have linear := pairs δ hδ _ (e.extension.extendAut_mem_congruenceSubgroup hε)
  refine ⟨_, mul_mem (ThetaTower.intTranslation_mem_Γ l m) linear, translation.mul
    (restrictsTo_heisenberg graded siegel factor kernel) fun z => ?_⟩
  rw [act_eq_map_mulVec, levi, map_ofReal_mul, mulVec_mulVec]

end Embedding

end GradedShimuraDatum

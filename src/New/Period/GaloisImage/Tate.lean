import Lib.Padic.Place.Liouville
import Lib.Lie.Padic.Exponential
import New.Period.GaloisImage.Unramified
import New.Period.GaloisImage.Functoriality
import New.Period.AlgebraicPoint.Height
import Lib.Hermitian.Adele.StrongApproximation
import Lib.Lie.Representation.BoundedOrbit
import Lib.Lie.Automorphism.InnerGroup
import Lib.Hermitian.Datum.ExtensionComponent

/-!
# Tate's conjecture and semisimplicity for the Galois Lie algebra

This file proves the analogues, for an algebraic point of a Shimura variety, of Faltings's theorems
on the Tate module. They let Galois stand in for the Mumford–Tate group in the step Large orbits.
The Lie algebra `𝔤` is quasi-split at all primes and the tower `T` canonical and of deep level
(`IsSmall`). The point `y` is defined over a number field `k` and has the Mumford–Tate
algebra `mt`. An element of `Aut(ℂ/k)` acts on level structures at `y` by an automorphism of
`𝔤 ⊗ 𝔸_f`, its *marking*. The logarithms at `l` of the markings span the Galois Lie algebra
`g_l ⊂ 𝔤 ⊗ ℚ_l` (`galoisLieAlgebra`). What commutes with `g_l` commutes with `mt`
(`centralizer_galoisLieAlgebra_le_centralizer_mumfordTate`). The algebra `s_l = [g_l, g_l]` lies in
`[mt, mt]`. If `mt` has zero centraliser, then `g_l` is semisimple
(`isSemisimpleSubalgebra_galoisLieAlgebraAt`); `AdjointCover` reduces other points to this case.

The proof is by finiteness, as for abelian varieties. A Galois-stable lattice gives a rational
automorphism `α`, which plays the part of an isogeny. All the points `α y` lie over one number
field, so they have bounded height by a bound of Szpiro type (`HasSzpiroBound`) and lie in finitely
many arithmetic orbits. The orbit determines `α` on `mt` up to an integral map. So a family of
`l`-adic automorphisms that is bounded on `g_l` is bounded on `mt`
(`mumfordTateAlgebra_le_boundedPart`).
-/

open Matrix Topology Set Filter Submodule
open scoped Matrix.Norms.Elementwise

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {l : ℕ} [Fact l.Prime]

/-! ### A lemma without Galois action

It serves `mem_centralizer_of_isSemisimple`, where it replaces a semisimple element by a
cocharacter. -/

/-- **A semisimple element becomes a grading over a totally real field.** Let `a ∈ 𝔤 ⊗ ℚ_l` be
semisimple. If the totally real field `F` contains a certain finite set, then `𝔤 ⊗ F ⊗ ℚ_l` has a
grading `h` (`ad h` is diagonalisable with integer eigenvalues) whose centraliser in `𝔤 ⊗ ℚ_l` is
that of `a`. -/
theorem exists_totallyReal_forall_exists_isGradingElement {a : Fin n → ℚ_[l]}
    (semisimple : Module.End.IsSemisimple (D.ad ℚ_[l] a).mulVecLin) :
    ∃ S : Set ℂ, S.Finite ∧ S ⊆ Complex.totallyReal ∧ ∀ E : D.WeilRestriction, S ⊆ E.F →
      ∃ h, E.datum.IsGradingElement h ∧ ∀ x, ⁅h, E.diagonal ℚ_[l] *ᵥ x⁆ = 0 ↔ ⁅a, x⁆ = 0 := by
  -- At a place `v` a grading `h₀` over `ℂ` has the centraliser of `a`. In `𝔤 ⊗ ℚ_l` so have its
  -- conjugates over `ℚ_l`.
  obtain ⟨v⟩ : Nonempty (PadicPlace l) := inferInstance
  have complex : Module.End.IsSemisimple (D.ad ℂ (v.ofPadic ∘ a)).mulVecLin :=
    LieLattice.isSemisimple_ad_comp v.ofPadic semisimple
  obtain ⟨h₀, graded : D.IsBoundedGrading (8 ^ n) h₀, -,
    kernel : D.kerAd h₀ = D.kerAd (v.ofPadic ∘ a)⟩ := D.isKilling.exists_isBoundedGrading complex
  have conjugate {ρ} (hρ : ρ ∈ v.decompositionGroup) (x) :
      ⁅ρ ∘ h₀, v.ofPadic ∘ x⁆ = 0 ↔ ⁅a, x⁆ = 0 :=
    have fixed : ρ ∘ v.ofPadic ∘ x = v.ofPadic ∘ x :=
      funext fun i ↦ v.apply_ofPadic_of_isometry hρ (x i)
    calc _ ↔ ⁅ρ ∘ h₀, ρ ∘ v.ofPadic ∘ x⁆ = 0 := by rw [fixed]
      _ ↔ ⁅h₀, v.ofPadic ∘ x⁆ = 0 := D.comp_lie_comp_eq_zero_iff (f := ρ.toRingHom) ρ.injective
      _ ↔ ⁅v.ofPadic ∘ a, v.ofPadic ∘ x⁆ = 0 := SetLike.ext_iff.1 kernel _
      _ ↔ _ := D.comp_lie_comp_eq_zero_iff v.ofPadic.injective
  -- Let `F` hold totally real numbers `α i` near the entries of `h₀`. An isometry over `F` takes
  -- `h₀` to a close grading that commutes with it, so fixes it.
  have pos : 0 < v.abs (2 * 8 ^ n).factorial := v.abs.pos (mod_cast Nat.factorial_ne_zero _)
  choose α real close using fun i ↦ v.exists_mem_totallyReal_abs_sub_lt (h₀ i) pos
  refine ⟨range α, finite_range α, range_subset_iff.2 real, fun E subset ↦ ?_⟩
  have rational (ρ) (carries : v.Carries E.F v ρ) : ρ ∘ h₀ = h₀ := by
    obtain ⟨fixes, hρ : ρ ∈ v.decompositionGroup⟩ := carries
    have mem : ρ ∘ h₀ ∈ D.kerAd (v.ofPadic ∘ a) :=
      D.mem_kerAd_comm.1 ((conjugate hρ a).2 (lie_self a))
    refine D.isKilling.eq_of_abs_sub_lt (v := v) graded (graded.comp ρ.toRingHom) (kernel.ge mem)
      fun i ↦ ?_
    have moved : v.abs (ρ (h₀ i) - α i) = v.abs (h₀ i - α i) := by
      rw [← hρ (h₀ i - α i), map_sub ρ, fixes _ (subset ⟨i, rfl⟩)]
    simpa using v.isPadic_abs.isNonarchimedean.abs_sub_lt (moved.trans_lt (close i)) (close i)
  -- So `h₀` lies over the completion of `F`. Put it at this place, and zero at the others. The
  -- first component `b 1` of the new vector `h` is `h₀`. All are gradings that commute with `Z(a)`.
  obtain ⟨h, near, zero_or⟩ := E.exists_component_eq le_rfl rational
  let b (σ) := E.component v.ofPadic σ h
  have first : b 1 = h₀ := near (eqOn_refl ..) fun _ ↦ rfl
  have each (σ) : D.IsGradingElement (b σ) ∧ ∀ x, ⁅a, x⁆ = 0 →
      ⁅b σ, v.ofPadic ∘ x⁆ = 0 := by
    obtain (zero : b σ = 0) | ⟨ρ, agree, hρ⟩ := zero_or v σ
    · -- For the grading zero, every vector has the degree zero.
      rw [zero]
      exact ⟨top_unique (le_iSup₂_of_le 0 (by simp) fun x _ ↦ by simp), fun _ _ ↦ zero_lie _⟩
    · rw [show b σ = ρ ∘ h₀ from near agree hρ]
      exact ⟨(graded.comp ρ.toRingHom).univ, fun x ↦ (conjugate hρ x).2⟩
  refine ⟨h, E.isGradingElement v.ofPadic fun σ ↦ (each σ).1, fun x ↦ ?_⟩
  calc ⁅h, E.diagonal ℚ_[l] *ᵥ x⁆ = 0 ↔ ∀ σ, ⁅b σ, v.ofPadic ∘ x⁆ = 0 := by
        simp only [b, E.lie_eq_zero_iff v.ofPadic, E.component_diagonal_mulVec]
    _ ↔ ⁅a, x⁆ = 0 := by
        refine ⟨fun zero ↦ ?_, fun zero σ ↦ (each σ).2 x zero⟩
        have commutes : ⁅h₀, v.ofPadic ∘ x⁆ = 0 := first ▸ zero 1
        exact (conjugate (one_mem _) x).1 commutes

namespace CongruenceTower

variable {T : D.CongruenceTower} {σ : GrowthScale} {s : ℕ} {v : PadicPlace l}
    {k : IntermediateField ℚ ℂ}
  {y : Fin n → ℝ} (hT : T.IsSmall σ s) (hy : T.IsDefinedOver k y)
include hT hy

/-! ### Bounded families

Here `T.padic l u` is the component at `l` of a marking `u`, and `T.log l u` its logarithm. For a
family of `l`-adic matrices `g i`, the subspace `boundedPart g` consists of the vectors with a
bounded orbit, and `placeAt l (g i)` is the adelic matrix that is `g i` at `l` and `1` elsewhere. A
rational subspace `V` gives `V ⊗ ℚ_l = V.piBaseChange ℚ_[l]`. -/

open FiniteAdele

omit hT hy in
/-- **The arithmetic quotient has finitely many points over a number field**, by the bound of
Szpiro type and Northcott's theorem. Let the
tower be small, so of deep level (`IsSmall`). A family of points of the domain that are defined over
the number field `k` meets only finitely many orbits of the arithmetic group `Γ`. -/
theorem IsSmall.exists_finite_forall_eq_act (hT : T.IsSmall σ s) [FiniteDimensional ℚ k] {ι : Type}
    {x : ι → Fin n → ℝ} (hx : ∀ i, T.IsDefinedOver k (x i)) :
    ∃ J : Set ι, J.Finite ∧ ∀ i, ∃ j ∈ J, ∃ γ ∈ T.Γ, x i = γ • x j := by
  -- The tower is effective, so its inequality of Szpiro type bounds the heights.
  obtain ⟨H, height_le⟩ : ∃ H, ∀ i, NumberField.absLogHeight (T.θ (x i)) ≤ H :=
    ⟨_, fun i ↦ hT.isEffective.hasSzpiroBound k ⟨x i, (hx i).mem⟩ (hx i).hasRatiosIn⟩
  -- So the coordinate ratios are numbers of `k` of bounded height, and there are finitely many of
  -- them.
  let ratios (i) (a : _ × _) := T.θ (x i) a.1 / T.θ (x i) a.2
  have finite : (range ratios).Finite :=
    (Finite.pi' fun _ ↦ (NumberField.finite_setOf_absLogHeight₁_le k H).image (↑)).subset <|
      range_subset_iff.2 fun i a ↦
        ⟨_, ((hx i).absLogHeight₁_div_le a.1 a.2).trans (height_le i), rfl⟩
  -- Take one index for each point of the quotient.
  obtain ⟨J, -, finite, all⟩ := finite.exists_subset_finite_image_eq image_univ.ge
  refine ⟨J, finite, fun i ↦ ?_⟩
  obtain ⟨j, hj, same : ratios j = ratios i⟩ := all.ge (mem_range_self i)
  obtain ⟨b, ne⟩ := Function.ne_iff.1 (T.baseModel.ne_zero _ (hx i).mem)
  exact ⟨j, hj, (T.proportional_iff _ (hx j).mem _ (hx i).mem).1
    (.of_div_eq ne fun a ↦ congrFun same.symm (a, b))⟩

section Family

variable {ι : Type} {g : ι → GL (Fin n) ℚ_[l]} (hg : ∀ i, g i ∈ D.autGroup ℚ_[l])
  (bounded : T.galoisLieAlgebra l y ≤ boundedPart g)
include hg bounded

/-- Let each vector of the Galois Lie algebra have a bounded orbit under a family `g` of
automorphisms of `𝔤 ⊗ ℚ_l`, and let `N > 0`. The adelic matrices that are `g i` at `l` and `1`
elsewhere conjugate the Galois image over some finite extension `L` of `k` into the congruence
subgroup of level `N`. -/
theorem exists_forall_conj_mem_congruenceSubgroup {N : ℕ} (pos : 0 < N) :
    ∃ L ≥ k, FiniteDimensional ℚ L ∧ ∀ u ∈ T.galoisImage L y, ∀ i, placeAt l (g i) *
      u.1 * (placeAt l (g i))⁻¹ ∈ FiniteAdele.congruenceSubgroup _ N := by
  -- Conjugation is bounded by some `lʲ` on the algebra `R` generated by the logarithms.
  let R := Algebra.adjoin ℚ_[l] (D.ad ℚ_[l] '' T.galoisLieAlgebra l y)
  obtain ⟨C, conj_le⟩ : ∃ C, ∀ i, ∀ X ∈ R, ‖(g i).1 * X * (g i)⁻¹.1‖ ≤ C * ‖X‖ := by
    refine Algebra.exists_forall_mem_adjoin_norm_conj_le (forall_mem_image.2 fun b hb ↦ ?_)
    exact (mem_boundedPart.1 (bounded hb)).imp fun _ le i ↦ by
      grw [← (hg i).ad_mulVec_eq_conj b (g i).mul_inv, D.norm_ad_le, le]
  obtain ⟨j, large : C < l ^ j⟩ :=
    pow_unbounded_of_one_lt C (Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt)
  -- Take a field over which all markings `u` have the level `l² lʲ N`.
  have l_pos : 0 < l := NeZero.pos l
  obtain ⟨L, le, finite, deep⟩ :=
    hT.exists_galoisImage_le hy (N := l ^ 2 * (l ^ j * N)) (by positivity)
  refine ⟨L, le, finite, fun u hu i ↦ ?_⟩
  have level : u ∈ T.K.level (l ^ j * N) := Subgroup.level_anti (dvd_mul_left ..) (deep hu)
  -- At the level `l²` a marking is a polynomial in its logarithm. So its conjugates at `l` are `1`
  -- modulo `N`.
  have mem : (T.padic l u).1 ∈ R :=
    Algebra.adjoin_mono
      (singleton_subset_iff.2 (mem_image_of_mem _ (log_mem_galoisLieAlgebra hu))) <|
      (hasPadicLog u).self_mem_adjoin
        (norm_padic_sub_one_lt (Subgroup.level_anti (dvd_mul_right ..) (deep hu)))
  have close : ‖(g i).1 * ((T.padic l u).1 - 1) * (g i)⁻¹.1‖ ≤ ‖(N : ℚ_[l])‖ := by
    grw [conj_le i _ (sub_mem mem (one_mem _)), large, norm_padic_sub_one_le level]
    simp [l_pos.ne']
  refine mem_congruenceSubgroup_iff_localPart.2 fun q _ ↦ ?_
  rw [map_mul, map_mul, map_inv]
  obtain rfl | ne := eq_or_ne q l
  · have aut : g i * localPart q u.1 * (g i)⁻¹ ∈ D.autGroup _ :=
      mul_mem (mul_mem (hg i) (padic_mem_autGroup _)) (inv_mem (hg i))
    rw [localPart_placeAt, mem_padicCongruenceSubgroup_iff_norm_le aut, matrixNorm_padicAbs]
    simpa [mul_sub, sub_mul] using! close
  · rw [localPart_placeAt_of_ne q ne, one_mul, inv_one, mul_one]
    exact mem_congruenceSubgroup_iff_localPart.1 (Subgroup.level_anti (dvd_mul_left ..) level) q

/-- **Boundedness**, as in Shafarevich's conjecture. If each vector of the Galois Lie algebra has a
bounded orbit under a family of `l`-adic automorphisms of `𝔤`, so has each vector of the
Mumford–Tate algebra over `ℚ_l`. -/
theorem mumfordTateAlgebra_le_boundedPart :
    (D.mumfordTateAlgebra y).piBaseChange ℚ_[l] ≤ boundedPart g := by
  -- Place `g i` at `l`, as `c i`. For some rational `β i` all `c i β i` have one denominator `d`.
  -- Over a large field `L` the `c i` conjugate the Galois image into the level `d² M`, so the
  -- `(β i)⁻¹` into the level `M` of `Γ`: the translates `(β i)⁻¹ y` lie over `L`.
  let c (i) := placeAt l (g i)
  obtain ⟨d, pos, classes⟩ := D.exists_uniform_denominator_mod_rationalGroup
  choose β den using fun i ↦ classes (c i) (placeAt_mem_autGroup (hg i))
  obtain ⟨L, le, _, level⟩ := exists_forall_conj_mem_congruenceSubgroup hT hy hg bounded
    (N := d ^ 2 * T.M) (by positivity)
  have defined (i) : T.IsDefinedOver L ((β i)⁻¹ • y) :=
    have := hT.toIsCanonical
    (hy.mono le).ratAct (g := β i) fun u hu ↦ by
      simpa [c, mul_assoc] using! (den i).inv.conj_mem_congruenceSubgroup_of_sq_mul (level u hu i)
  -- Each is equivalent to one with an index `j` in a finite set `J`.
  obtain ⟨J, finite, orbits⟩ := hT.exists_finite_forall_eq_act defined
  intro x hx
  obtain ⟨B, bound⟩ := (finite.image fun j ↦ ‖(g j).1 *ᵥ x‖).bddAbove
  refine mem_boundedPart.2 ⟨‖(d * d : ℚ_[l])‖⁻¹ * B, fun i ↦ ?_⟩
  obtain ⟨j, hj, γ, -, orbit : (β i)⁻¹ • y = γ • ((β j)⁻¹ • y)⟩ := orbits i
  -- The points differ by an integral `γ`, so `δ = β i γ (β j)⁻¹` fixes `y`, hence `mt`.
  let δ := β i * (autToRational γ * (β j)⁻¹)
  have still : δ • y = y := by
    simpa [δ, mul_smul, smul_eq_iff_eq_inv_smul] using! (toRat_smul ..).trans orbit.symm
  have fixes : (δ.1.toPadic l).1 *ᵥ x = x := map_mulVec_eq_self_of_ratAct_eq δ.2 hy.mem still hx
  -- And `c i δ (c j)⁻¹` has the denominator `d²`.
  have bounded : HasDenominator (d * d) (c i * δ.1.toAdelic * (c j)⁻¹) := by
    simpa [δ, mul_assoc] using!
      ((den i).mul_right_of_mem (toRat_toAdelic_mem_congruenceSubgroup_one γ.1)).mul (den j).inv
  calc _ = ‖(g i * δ.1.toPadic l * (g j)⁻¹).1 *ᵥ (g j).1 *ᵥ x‖ := by
        simp only [Units.val_mul, ← mulVec_mulVec, GeneralLinearGroup.inv_mulVec_mulVec, fixes]
    _ ≤ ‖(d * d : ℚ_[l])‖⁻¹ * ‖(g j).1 *ᵥ x‖ := by
        simpa only [c, map_mul, map_inv, localPart_placeAt, localPart_toAdelic, supNorm_eq_norm,
          Nat.cast_mul] using (bounded l).supNorm_mulVec_le
    _ ≤ _ := by grw [← bound ⟨j, hj, rfl⟩]

end Family

/-! ### Tate's conjecture

The boundedness theorem is applied to the families given by a cocharacter and by a unipotent group.
-/

/-- Let `ad h` be diagonalisable over `ℚ_l` with integer eigenvalues. If the parabolic subalgebra of
degrees `≥ 0` contains the Galois Lie algebra, it contains the Mumford–Tate algebra. -/
theorem mumfordTateAlgebra_le_degreeGE {h : Fin n → ℚ_[l]} (grading : D.IsGradingElement h)
    (le : T.galoisLieAlgebra l y ≤ D.degreeGE h 0) :
    (D.mumfordTateAlgebra y).piBaseChange ℚ_[l] ≤ D.degreeGE h 0 := by
  rw [← grading.boundedPart_gradingCocharacter] at le ⊢
  exact mumfordTateAlgebra_le_boundedPart hT hy
    (fun _ ↦ D.gradingCocharacter_mem_autGroup grading) le

section Centralizer

variable {a : Fin n → ℚ_[l]} (ha : a ∈ (T.galoisLieAlgebra l y).centralizer)
include ha

/-- A grading `a` (`ad a` is diagonalisable with integer eigenvalues) that commutes with the Galois
Lie algebra commutes with the Mumford–Tate algebra, since its centraliser is the intersection of two
parabolic subalgebras. -/
theorem mem_centralizer_of_isGradingElement (grading : D.IsGradingElement a) :
    a ∈ ((D.mumfordTateAlgebra y).piBaseChange ℚ_[l]).centralizer := by
  rw [D.mem_centralizer_iff_le_degreePart] at ha ⊢
  have nonneg :=
    mumfordTateAlgebra_le_degreeGE hT hy grading fun _ hx ↦ D.mem_degrees_of_subset (ha hx)
  have nonpos :=
    mumfordTateAlgebra_le_degreeGE hT hy grading.neg fun _ hx ↦ D.mem_degrees_neg (ha hx)
  intro x hx
  have both : x ∈ D.degrees a (Ici 0 ∩ Iic 0) := D.degrees_inter.ge
    ⟨nonneg hx, neg_neg a ▸ D.mem_degrees_neg (nonpos hx)⟩
  simpa [Ici_inter_Iic] using both

/-- A semisimple element `a` that commutes with the Galois Lie algebra commutes with the
Mumford–Tate algebra. -/
theorem mem_centralizer_of_isSemisimple
    (semisimple : Module.End.IsSemisimple (D.ad ℚ_[l] a).mulVecLin) :
    a ∈ ((D.mumfordTateAlgebra y).piBaseChange ℚ_[l]).centralizer := by
  -- Replace `a` by a grading `h` of `𝔤 ⊗ F`, for a field `F` over which there is a tower `T'`.
  obtain ⟨S, finite, real, gradings⟩ := exists_totallyReal_forall_exists_isGradingElement semisimple
  obtain ⟨E, T', _, _, subset : S ⊆ E.F, hT'⟩ :=
    T.isFaithful.exists_weilRestriction_isSmall hT.isSmallWithSpecialBasePoint finite real
  let ι := E.diagonal ℚ_[l]
  let y' := E.diagonalPoint y
  obtain ⟨h, grading, same : ∀ x, ⁅h, ι *ᵥ x⁆ = 0 ↔ ⁅a, x⁆ = 0⟩ := gradings E subset
  -- So `a` centralises a subspace if and only if `h` centralises its image.
  have transfer (U : Submodule _ _) :
      a ∈ U.centralizer ↔ h ∈ (U.map ι.mulVecLin).centralizer :=
    (forall_mem_image.trans (forall₂_congr fun x _ ↦ same x)).symm
  -- The diagonal embedding `ι` is a homomorphism whose image has zero centraliser. So the Galois
  -- Lie algebra and the Mumford–Tate algebra of the image `y'` of `y` are images of those of `y`.
  have diagonal := E.isHom_diagonal ℚ
  obtain ⟨k', hy', galois⟩ : ∃ k', T'.IsDefinedOver k' y' ∧
      T'.galoisLieAlgebra l y' = (T.galoisLieAlgebra l y).map ι.mulVecLin := by
    obtain ⟨k', -, hy', galois⟩ := hy.exists_galoisLieAlgebra_eq_map T' (V := ⊤)
      (stable := isNormalisedSubalgebra_top hy.mem) (hom := fun a _ b _ ↦ diagonal.mulVec_lie a b)
      (mem := by simpa using E.mapsTo_diagonal hy.mem)
      (free := by simpa using E.centralizer_range_diagonal_eq_bot)
    exact ⟨k', by simpa using hy', by simpa using galois l⟩
  have mt_eq : (E.datum.mumfordTateAlgebra y').piBaseChange ℚ_[l] =
      ((D.mumfordTateAlgebra y).piBaseChange ℚ_[l]).map ι.mulVecLin := by
    simpa [piBaseChange_map] using congr(piBaseChange ℚ_[l] $(mumfordTateAlgebra_mulVec diagonal y))
  -- Thus `h` centralises the Galois Lie algebra of `y'`, hence its Mumford–Tate algebra.
  rw [transfer, ← galois] at ha
  rw [transfer, ← mt_eq]
  exact mem_centralizer_of_isGradingElement hT' hy' ha grading

/-- A nilpotent element `a` that commutes with the Galois Lie algebra commutes with the Mumford–Tate
algebra, since the vectors with a bounded orbit under the group `exp (s · ad a)` are those that
commute with `a`. -/
theorem mem_centralizer_of_isNilpotent (nilpotent : IsNilpotent (D.ad ℚ_[l] a)) :
    a ∈ ((D.mumfordTateAlgebra y).piBaseChange ℚ_[l]).centralizer := by
  have mem_iff (U) : a ∈ U.centralizer ↔ U ≤ boundedPart fun s : ℚ_[l] ↦ D.expAdUnit (s • a) := by
    rw [D.boundedPart_expAdUnit nilpotent]
    exact mem_centralizer_iff'
  rw [mem_iff] at ha ⊢
  exact mumfordTateAlgebra_le_boundedPart hT hy (fun _ ↦ D.expAdUnit_mem_autGroup) ha

end Centralizer

/-- **Tate's conjecture for `𝔤`.** An element of `𝔤 ⊗ ℚ_l` that commutes with the Galois Lie algebra
commutes with the Mumford–Tate algebra: it lies in `Z(mt) ⊗ ℚ_l`, where `Z(mt)` is the stabiliser of
`y`. -/
theorem centralizer_galoisLieAlgebra_le_centralizer_mumfordTate :
    (T.galoisLieAlgebra l y).centralizer ≤ (D.stabilizer y).piBaseChange ℚ_[l] := by
  -- The Jordan components `b` and `x` of an element of the centraliser lie in it too.
  rw [← D.centralizer_piBaseChange]
  intro a ha
  obtain ⟨b, x, rfl, semisimple, nilpotent, polynomial, -⟩ :=
    D.isKilling.exists_eq_isSemisimple_add_isNilpotent a
  have hx : x ∈ (T.galoisLieAlgebra l y).centralizer :=
    fun c hc ↦ D.kerAd_le_of_mem_adjoin polynomial (ha c hc)
  exact add_mem (mem_centralizer_of_isSemisimple hT hy (by simpa using sub_mem ha hx) semisimple)
    (mem_centralizer_of_isNilpotent hT hy hx nilpotent)

omit hT hy in
/-- For a point `y` of the domain, the complex span of the Galois Lie algebra `g_l`, taken through
the embedding `ℚ_l → ℂ` of the place `v`, commutes with the complex span of the stabiliser of `y`,
the centraliser `Z(mt)` of its Mumford–Tate algebra in `𝔤`. -/
theorem galoisLieAlgebraAt_le_centralizer_stabilizer (mem : y ∈ D.domain) :
    T.galoisLieAlgebraAt v y ≤ (D.stabilizer y).complexSpan.centralizer := by
  -- It lies in the span of the space `U` of what normalises all subalgebras that `y` normalises.
  let U := sInf (normalizer '' {V | D.IsNormalisedSubalgebra V y})
  have le : T.galoisLieAlgebra l y ≤ U.piBaseChange ℚ_[l] := fun _ hx ↦
    mem_piBaseChange_sInf.2 (Set.forall_mem_image.2 fun _ hV ↦ galoisLieAlgebra_le_normalizer hV hx)
  have commutes : U ≤ (D.stabilizer y).centralizer :=
    le_centralizer_stabilizer mem fun V hV ↦ sInf_le ⟨V, hV, rfl⟩
  rw [D.centralizer_piBaseChange]
  exact galoisLieAlgebraAt_le_complexSpan (le.trans (piBaseChange_mono commutes))

/-- Tate's conjecture over `ℂ`: the centraliser of the complex span of the Galois Lie algebra at the
place `v` is the complex span of the stabiliser `Z(mt)` of `y`. -/
theorem centralizer_galoisLieAlgebraAt :
    (T.galoisLieAlgebraAt v y).centralizer = (D.stabilizer y).complexSpan := by
  -- Extend the scalars in Tate's conjecture from `ℚ_l` to `ℂ`.
  refine le_antisymm ?_
    (le_transporter_comm.1 (galoisLieAlgebraAt_le_centralizer_stabilizer hy.mem))
  let := v.ofPadic.toAlgebra
  have complex := piBaseChange_mono (L := ℂ)
    (centralizer_galoisLieAlgebra_le_centralizer_mumfordTate (l := l) hT hy)
  rwa [← D.centralizer_piBaseChange, piBaseChange_piBaseChange] at complex

/-! ### The semisimple part -/

omit hT hy in
variable (T v y) in
/-- The *derived Galois Lie algebra* `s_l = [g_l, g_l]`, where `g_l` is the complex span of the
Galois Lie algebra at the place `v`. At an algebraic point it is the semisimple part of `g_l`
(`isSemisimpleSubalgebra_derivedGaloisLieAlgebra`, `galoisLieAlgebraAt_le_sup`). -/
noncomputable abbrev derivedGaloisLieAlgebra : Submodule ℂ (Fin n → ℂ) :=
  ⁅T.galoisLieAlgebraAt v y, T.galoisLieAlgebraAt v y⁆

omit hT hy in
/-- The algebra `s_l` is an ideal of `g_l`. -/
theorem isIdeal_derivedGaloisLieAlgebra :
    (T.derivedGaloisLieAlgebra v y).IsIdeal (T.galoisLieAlgebraAt v y) :=
  let _ := v.ofPadic.toAlgebra
  (isSubalgebra_galoisLieAlgebra.piBaseChange ℂ).isIdeal_lie

omit hT hy in
/-- The algebra `s_l` lies in `[mt, mt]_ℂ`. -/
theorem derivedGaloisLieAlgebra_le_complexSpan (mem : y ∈ D.domain) :
    T.derivedGaloisLieAlgebra v y ≤ (D.derivedMumfordTateAlgebra y).complexSpan := by
  -- In `⁅a, b⁆` the element `b` normalises `mt`, so is `e + z` with `e ∈ [mt, mt]` and `z` in the
  -- stabiliser of `y`. The element `a` commutes with `z` and normalises `[mt, mt]`.
  refine lie_le_iff.2 fun a ha b hb ↦ ?_
  have stable := isNormalisedSubalgebra_mumfordTateAlgebra mem
  have normalises := galoisLieAlgebraAt_le_complexSpan (galoisLieAlgebra_le_normalizer stable) hb
  rw [normalizer_mumfordTateAlgebra mem, complexSpan, piBaseChange_sup] at normalises
  obtain ⟨e, he, z, hz, rfl⟩ := mem_sup.1 normalises
  rw [lie_add, show ⁅a, z⁆ = 0 from galoisLieAlgebraAt_le_centralizer_stabilizer mem ha z hz,
    add_zero]
  exact galoisLieAlgebraAt_le_normalizer stable.bracket ha e he

omit hT hy in
/-- Let `P` be the image of the complex Galois Lie algebra under the Killing-orthogonal projection
to `[mt, mt]_ℂ`. Then `[P, P]` is the derived Galois Lie algebra `s_l = [g_l, g_l]`. So `P = s_l`
once `P` is known to be semisimple. -/
theorem lie_map_proj_galoisLieAlgebraAt (mem : y ∈ D.domain) :
    ⁅(T.galoisLieAlgebraAt v y).map (D.proj (D.derivedMumfordTateAlgebra y).complexSpan).mulVecLin,
      (T.galoisLieAlgebraAt v y).map
        (D.proj (D.derivedMumfordTateAlgebra y).complexSpan).mulVecLin⁆ =
    T.derivedGaloisLieAlgebra v y := by
  -- The projection keeps the brackets of `g_l`, which normalises `[mt, mt]_ℂ`, and fixes `s_l`.
  set 𝔡 := (D.derivedMumfordTateAlgebra y).complexSpan
  set π := (D.proj 𝔡).mulVecLin
  have h𝔡 : D.IsSemisimpleSubalgebra 𝔡 :=
    isSemisimpleSubalgebra_complexSpan_derivedMumfordTateAlgebra mem
  have normalises : T.galoisLieAlgebraAt v y ≤ 𝔡.normalizer :=
    galoisLieAlgebraAt_le_normalizer (isNormalisedSubalgebra_derivedMumfordTateAlgebra mem)
  have fixes : EqOn π id (T.derivedGaloisLieAlgebra v y) := fun _ hx ↦
    h𝔡.nondegenerate.orthogonalProj_eq_self_iff.2 (derivedGaloisLieAlgebra_le_complexSpan mem hx)
  calc _ = (T.derivedGaloisLieAlgebra v y).map π :=
        (map_bracket fun _ ha b _ ↦ h𝔡.proj_mulVec_lie (normalises ha) b).symm
    _ = _ := SetLike.coe_injective fixes.image_eq_self

/-! ### Points whose Mumford–Tate algebra has zero centraliser `D.stabilizer y` -/

variable (free : D.stabilizer y = ⊥)
include free

/-- If the Mumford–Tate algebra of `y` has zero centraliser, then the Galois Lie algebra `g_l` has
zero centraliser in `𝔤_ℂ`. -/
theorem centralizer_galoisLieAlgebraAt_eq_bot : (T.galoisLieAlgebraAt v y).centralizer = ⊥ := by
  rw [centralizer_galoisLieAlgebraAt hT hy, free]
  exact piBaseChange_bot

/-- **Semisimplicity.** Let the Mumford–Tate algebra of `y` have zero centraliser in `𝔤` (`free`).
Then the complex span of the Galois Lie algebra `g_l` at the place `v` over `l` is semisimple
(spanned by its brackets, with the Killing form of `𝔤` nondegenerate on it). -/
theorem isSemisimpleSubalgebra_galoisLieAlgebraAt :
    D.IsSemisimpleSubalgebra (T.galoisLieAlgebraAt v y) := by
  -- Work over `ℚ_l`, where `𝔩 = g_l` has zero centraliser by Tate's conjecture. It lies in the
  -- normaliser of `mt`, which is `𝔡 = [mt, mt]`.
  let := v.ofPadic.toAlgebra
  let 𝔩 := T.galoisLieAlgebra l y
  let 𝔡 := (D.derivedMumfordTateAlgebra y).piBaseChange ℚ_[l]
  have centerless : 𝔩.centralizer = ⊥ := by
    simpa [free] using centralizer_galoisLieAlgebra_le_centralizer_mumfordTate (l := l) hT hy
  have inside : 𝔩 ≤ 𝔡 := by
    simpa [normalizer_mumfordTateAlgebra hy.mem, free] using
      galoisLieAlgebra_le_normalizer (isNormalisedSubalgebra_mumfordTateAlgebra hy.mem)
  -- If `𝔩` is not semisimple, it has a vector of positive degree for a grading `h` whose parabolic
  -- subalgebra contains `𝔩`, so also `𝔡`.
  suffices D.IsSemisimpleSubalgebra 𝔩 from this.piBaseChange
  by_contra not_semisimple
  obtain ⟨h, grading, nonneg : 𝔩 ≤ D.degreeGE h 0, meets : ¬Disjoint 𝔩 (D.degreeGE h 1), -⟩ :=
    D.isKilling.exists_not_disjoint_degreeGE_one isSubalgebra_galoisLieAlgebra
      centerless not_semisimple
  have 𝔡_nonneg : 𝔡 ≤ D.degreeGE h 0 := (piBaseChange_mono derivedMumfordTateAlgebra_le).trans
    (mumfordTateAlgebra_le_degreeGE hT hy grading.univ nonneg)
  -- But the semisimple `𝔡` has no vector of positive degree.
  have disjoint : Disjoint 𝔡 (D.degreeGE h 1) :=
    (isSemisimpleSubalgebra_derivedMumfordTateAlgebra hy.mem).piBaseChange.disjoint_degreeGE_one
      𝔡_nonneg
  exact meets (disjoint.mono_left inside)

end CongruenceTower

end HermitianDatum

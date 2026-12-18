import Lib.Hermitian.Thick.ShortBasis
import Lib.Hermitian.Slice.SpecialPoint
import Lib.Hermitian.Slice.Denominator
import Lib.Hermitian.SliceConjugation.Stable
import New.Shimura.GaloisOrbit.Families.SubHodgeStructure
import New.Shimura.GaloisOrbit.UniformizedModel.Tower
import New.Shimura.GaloisOrbit.Descent

/-!
# A Galois degeneration gives a small slice

By the step "Dichotomy" a point `y` of a Shimura variety `Γ \ X` has height polynomial in its degree
unless it has a Galois degeneration of such a size.
This file shows that it then lies on a weakly special subdomain
of positive dimension and bounded complexity, such as a factor of a product. On it the step "Large
orbits" finds a point with smaller Mumford–Tate algebra (`Descent`). Here `X ⊆ 𝔤_ℝ` is a hermitian
symmetric domain, and the Lie algebra `𝔤` over `ℤ` is a variation of Hodge structure
(`CongruenceTower.adjointHodgeVariation`). A *Galois degeneration* of size `N` is a degenerating
family of pairs through `y` such that (1) the quotients of the monodromies of its two points lie in
the linear span of the Galois action on the level structures at `y` (`galoisSpan`), and (2) their
span, hence the algebra `A` that they generate, has generators with entries at most `N` in an
admitted basis.

Main result (`hasSmallSlice_of_galoisDegeneration`): then `y` has a *small slice* (`HasSmallSlice`).
That is, its Mumford–Tate algebra `mt y` has an ideal that is not central and whose
Killing-orthogonal projection has bounded denominator. Take `[W, W]`, for `W = {a | ad a ∈ A}`. By
`Families.SubHodgeStructure`, `[y, W_ℝ] ⊆ W_ℝ` and the slice `X ∩ (y + W_ℝ)` holds a second point.
Galois preserves all rational subalgebras that `y` normalises, hence so does `W` by (1); this puts
`[W, W]` into `mt y`. And (2) gives the bound.
-/

open Matrix Size Set Filter Topology HermitianDatum Module

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n}

section

variable {W : Submodule ℚ (Fin n → ℚ)} {y : Fin n → ℝ}

/-- If `W` normalises all subalgebras that `y` normalises, it commutes with the stabiliser of
`y`. -/
theorem le_centralizer_stabilizer (hy : y ∈ D.domain)
    (normal : ∀ V, D.IsNormalisedSubalgebra V y → W ≤ V.normalizer) :
    W ≤ (D.stabilizer y).centralizer := by
  -- The point `y` normalises the line through each vector `a` of its stabiliser, and what
  -- normalises this line commutes with it.
  refine Submodule.le_transporter_comm.1 fun a ha ↦ ?_
  have abelian : (ℚ ∙ a) ≤ (ℚ ∙ a).centralizer := by
    simp [Submodule.mem_centralizer_span_singleton_iff]
  have line : D.IsNormalisedSubalgebra (ℚ ∙ a) y := isNormalisedSubalgebra_of_le_stabilizer hy
    (abelian.trans Submodule.centralizer_le_normalizer) (by simpa)
  have eq : (ℚ ∙ a).normalizer = (ℚ ∙ a).centralizer :=
    line.normalizer_eq_sup_centralizer.trans (sup_of_le_right abelian)
  exact Submodule.mem_centralizer_iff_le_centralizer_span.2 ((normal _ line).trans_eq eq)

/-- If `W` is one of the subalgebras that `y` normalises, and normalises them all, then its derived
algebra `[W, W]` is an ideal of the Mumford–Tate algebra of `y`. -/
theorem IsNormalisedSubalgebra.isIdeal_lie_mumfordTateAlgebra
    (stable : D.IsNormalisedSubalgebra W y)
    (normal : ∀ V, D.IsNormalisedSubalgebra V y → W ≤ V.normalizer) :
    ⁅W, W⁆.IsIdeal (D.mumfordTateAlgebra y) := by
  -- For `M = mt y` we have `W ⊆ N(M) = M + Z(M)`, with `[W, M] ⊆ M` and `[W, Z(M)] = 0`.
  have hM := isNormalisedSubalgebra_mumfordTateAlgebra (D := D) stable.mem
  have commute : D.stabilizer y ≤ W.centralizer :=
    Submodule.le_transporter_comm.1 (le_centralizer_stabilizer stable.mem normal)
  have acts : W ≤ W.transporter (D.mumfordTateAlgebra y) := calc
    W ≤ D.mumfordTateAlgebra y ⊔ D.stabilizer y :=
      (normal _ hM).trans_eq hM.normalizer_eq_sup_centralizer
    _ ≤ _ := sup_le (Submodule.le_transporter_comm.1 (normal _ hM))
      (commute.trans (Submodule.transporter_mono le_rfl bot_le))
  exact ⟨Submodule.lie_le_iff.2 acts, stable.bracket.mumfordTateAlgebra_le_normalizer⟩

end

namespace CongruenceTower

open UniformizedModel

/-- The *adjoint Hodge variation*: the lattice `𝔤` as a variation of Hodge structure over `Γ\X`,
with its level structures. The group `Γ` acts by its matrices, the operator `K y = 2 ad y` gives the
Hodge structure at `y`, the metric is the Hodge form `-B(·, θ_y ·)`, and two points are conjugate
modulo `r` if a field automorphism takes one to the other and acts on `𝔤 / r 𝔤` as the identity. The
admitted changes of basis are the automorphisms of `𝔤` that keep `X`. Galois degenerations in a
tower refer to this variation. -/
def adjointHodgeVariation (T : D.CongruenceTower) :
    T.toUniformizedModel.HodgeVariation (Fin n) where
  φ := (Units.coeHom _).comp (D.aut.subtype.comp T.baseModel.Γ.subtype)
  frames := D.aut
  exists_sublattice := ⟨1, by simp, fun γ ↦ by
    have level : γ.1 ∈ D.congruenceSubgroup 4 :=
      D.congruenceSubgroup_anti T.four_dvd (T.le_congruenceSubgroup_M γ.2)
    simpa using! MonoidHom.mem_ker.1 level⟩
  IsConjugateMod := T.IsConjugateAtLevel
  D := D
  π := .refl _
  isHolomorphicMap := T.baseModel.isLocalEmbedding.isHolomorphicMap
  K y := (2 : ℝ) • D.ad ℝ y
  H y := D.hodgeForm y
  map_eq_one {_ _ g} h := by
    obtain ⟨u, marking, level⟩ := h ⟨_, base_mem_domain⟩
    rw [eq_of_marking marking (marking_refl_act base_mem_domain g), markingOfΓ_mem_level] at level
    exact level
  continuous_K := by fun_prop
  continuous_H := D.continuous_hodgeForm.comp continuous_subtype_val
  posDef y := posDef_hodgeForm y.2
  equivariant g y := by simp [aut_smul_def, isEndomorphism_of_mem_aut g.1.2 ℝ y]
  invariant g y := transpose_mul_hodgeForm_act_mul g.1
  isHodgeMetricAt hf := hf.isHodgeMetricAt
  isComparable := HodgeNormsComparable.isComparable

variable {T : D.CongruenceTower} {σ : GrowthScale} {b s t : ℕ} {y : D.domain}
    {k : IntermediateField ℚ ℂ}

/-- An integral matrix that keeps the integral vectors of a rational subspace keeps the subspace. -/
theorem _root_.Submodule.map_le_of_forall_intCast_mem {ι} [Fintype ι] {U : Submodule ℚ (ι → ℚ)}
    {z : Matrix ι ι ℤ} (keeps : ∀ x, (↑) ∘ x ∈ U → (↑) ∘ (z *ᵥ x) ∈ U) :
    U.map (z.map (↑)).mulVecLin ≤ U := by
  -- A vector `b` of `U` has an integral multiple `x = d b`, and `z x = d (z b)`.
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨d, pos, x, x_eq⟩ := Submodule.exists_intCast_eq_nsmul b
  have multiple : (↑) ∘ (z *ᵥ x) ∈ U := keeps x (x_eq.symm ▸ nsmul_mem hb d)
  rwa [intCast_comp_mulVec, x_eq, mulVec_smul, ← Nat.cast_smul_eq_nsmul ℚ,
    U.smul_mem_iff (by positivity)] at multiple

/-- Let `U` be a rational subalgebra with `[y, U] ⊆ U_ℝ`, and let an automorphism `τ` of `ℂ` take
`y` to `g⁻¹ y`, acting trivially on `𝔤 / r 𝔤` (`IsConjugateAtLevel`). Then `g ∈ Γ` preserves `U`
modulo `r`: it maps each integral vector `x` of `U` to a vector congruent to one of `U`. -/
theorem exists_mulVec_add_smul_mem_of_isConjugateAtLevel {U} (stable : D.IsNormalisedSubalgebra U y)
    {r} [NeZero r] {τ} {g : T.Γ} (level : T.IsConjugateAtLevel r τ y (g⁻¹ • y)) {x}
    (hx : (↑) ∘ x ∈ U) : ∃ e, (↑) ∘ ((g.1 : GL _ ℤ).1 *ᵥ x + r • e) ∈ U := by
  -- Take a marking `u ≡ 1` by which `τ` takes `y` to `g⁻¹ y`, and let `γ` be the matrix of `g`.
  obtain ⟨u, marking : T.Marking τ y (g.1⁻¹ • y.1) u, level⟩ := level
  let γ : GL (Fin n) ℤ := g.1
  -- Write `u` as a matrix `w` over `ℤ̂`.
  obtain ⟨w, w_eq : w.map FiniteAdele.ofProfinite = u.1,
      trivial : w.1.map (ProfiniteInt.reduce r) = 1⟩ :=
    FiniteAdele.mem_congruenceSubgroup_iff_exists_profinite.1 level
  -- The marking `g u`, with the matrix `v = γ w`, leads from `y` to `y`, so keeps `U` by rigidity.
  have moved : T.Marking τ y y (T.markingOfΓ g * u) := by
    simpa [← mul_smul] using marking_act_right marking g
  let v := γ.map (Int.castRingHom _) * w
  have v_eq : v.map FiniteAdele.ofProfinite = (T.markingOfΓ g * u).1 :=
    Units.ext (by simp [v, γ, coe_markingOfΓ, ← w_eq, Function.comp_def])
  have keeps : U.IsAdelicImage (v.map FiniteAdele.ofProfinite) U :=
    v_eq ▸ moved.isAdelicImage_self stable
  -- So `v x ≡ x'` for an integral vector `x'` of `U`, and `v ≡ γ`.
  obtain ⟨x', x'_mem, image : v.1.map (ProfiniteInt.reduce r) *ᵥ (↑) ∘ x = (↑) ∘ x'⟩ :=
    keeps.exists_mulVecModEq hx r
  have congruent : ((↑) ∘ (γ.1 *ᵥ x) : _ → ZMod r) = (↑) ∘ x' := by
    simpa [intCast_comp_mulVec, v, trivial, Function.comp_def (ProfiniteInt.reduce r)] using image
  obtain ⟨e, rfl⟩ := ZMod.exists_eq_add_nsmul_of_intCast_comp_eq congruent
  exact ⟨e, x'_mem⟩

/-- The linear span of the Galois group of `y` preserves every rational subalgebra `U` with
`[y, U] ⊆ U_ℝ`, such as the Mumford–Tate algebra of `y`. Precisely, let the integral matrix `z` lie
in `galoisSpan y`: it is in the kernel of each integral linear form `ψ` such that `r ∣ ψ g` whenever
`g ∈ Γ` and an automorphism of `ℂ` takes `y` to `g⁻¹ y`, acting trivially on `𝔤 / r 𝔤`. Then `z`
maps `U` into `U`. -/
theorem map_le_of_mem_galoisSpan {U} (stable : D.IsNormalisedSubalgebra U y) {z}
    (mem : z ∈ T.adjointHodgeVariation.galoisSpan y) : U.map (z.map (↑)).mulVecLin ≤ U :=
  Submodule.map_le_of_forall_intCast_mem fun _ hx => LevelLattice.mulVec_mem_of_mem_galoisSpan mem
    fun _ _ _ _ level => exists_mulVec_add_smul_mem_of_isConjugateAtLevel stable level hx

/-- **A Galois degeneration gives a small slice.** Let `y` have a Galois degeneration
(`HasGaloisDegeneration`): `y` and a second point move in a family that degenerates, and
the matrices that compare their monodromies lie in the linear span of the Galois action on the level
structures at `y`. Let the linear span of these matrices have generators with entries `≤ σ s`, up to
an integral automorphism. Then the Mumford–Tate algebra of `y` has an ideal that is not central and
whose Killing-orthogonal projection has denominator at most `σ (s + 26)`. So `y` lies on a weakly
special subdomain that is not a point and has bounded complexity. Here `σ` is a fast growing
sequence of bounds (`GrowthScale`) with `σ s ^ σ.dim s ≤ σ (s + 1)`, and `σ.dim s` bounds `(dim 𝔤)²`
and the structure constants. -/
theorem hasSmallSlice_of_galoisDegeneration (size : D.toLieLattice.SizeLE (σ.dim s))
    (sq_le : n * n ≤ σ.dim s)
    (link : T.adjointHodgeVariation.HasGaloisDegeneration y (σ s)) :
    D.HasSmallSlice y (σ (s + 26)) := by
  -- The part `W` in `𝔤` of the monodromy algebra is normalised at `y`, and `y' - y ∈ W_ℝ` for
  -- some `y' ≠ y`.
  obtain ⟨𝔡, start, generators, spans⟩ := link
  let 𝔄 := 𝔡.monodromyAlgebra (T.adjointHodgeVariation.ρ ℚ)
  let W := 𝔄.toSubmodule.comap (D.ad ℚ)
  let A := 𝔡.monodromyAlgebra (T.adjointHodgeVariation.ρ ℝ)
  have mem_W {a} : a ∈ W.realSpan ↔ D.ad ℝ a ∈ A := by
    have span : spanOver ℚ ℝ (SetLike.coe 𝔄) = A.toSubmodule := by
      rw [spanOver_adjoin, ← range_comp]
      rfl
    rw [← Subalgebra.mem_toSubmodule, ← span]
    exact D.mem_piBaseChange_comap_ad_iff
  -- The real monodromy algebra `A` is a sub-Hodge structure, for the operator `K = 2 ad`.
  obtain ⟨⟨y', ne, K_difference⟩, K_hodge⟩ :
      (∃ y' ≠ y, (2 : ℝ) • D.ad ℝ y'.1 - (2 : ℝ) • D.ad ℝ y ∈ A) ∧
        ∀ z ∈ A, ⁅(2 : ℝ) • D.ad ℝ y, z⁆ ∈ A :=
    start ▸ T.adjointHodgeVariation.exists_K_sub_mem_and_lie_mem 𝔡
  have halve {z} : (2 : ℝ) • z ∈ A → z ∈ A := (A.toSubmodule.smul_mem_iff two_ne_zero).1
  have difference : D.ad ℝ (y' - y) ∈ A := halve (by rwa [map_sub, smul_sub])
  have hodge (z) (hz : z ∈ A) : ⁅D.ad ℝ y, z⁆ ∈ A :=
    halve (by simpa [Ring.lie_def, smul_sub] using K_hodge z hz)
  have stable : D.IsNormalisedSubalgebra W y := by
    refine ⟨y.2, D.isSubalgebra_comap_ad 𝔄, fun a ha ↦ ?_⟩
    rw [mem_W, D.ad_lie]
    exact hodge _ (mem_W.1 ha)
  -- It normalises each subalgebra `V` that `y` normalises, as the monodromy quotients keep `V`. So
  -- its derived algebra is an ideal of `mt y`.
  have normal (V) (hV : D.IsNormalisedSubalgebra V y) : W ≤ V.normalizer := fun z hz =>
    mulVec_mem_of_mem_adjoin hz <| forall_mem_range.2 fun i v hv =>
      map_le_of_mem_galoisSpan hV (spans i) ⟨v, hv, rfl⟩
  have ideal : ⁅W, W⁆.IsIdeal (D.mumfordTateAlgebra y) :=
    stable.isIdeal_lie_mumfordTateAlgebra normal
  -- The ideal has the same slice as `W`. As `y' ≠ y`, this slice is not a point.
  have mem : y'.1 ∈ D.slice ⁅W, W⁆ y := stable.slice_bracket.ge ⟨y'.2, mem_W.2 difference⟩
  have moves : ¬ ⁅W, W⁆ ≤ D.stabilizer y := fun fixes ↦
    ne (Subtype.ext (eq_of_mem_slice_of_le_stabilizer y.2 fixes mem))
  -- Both `W` and the ideal are small in a basis `a`, which comes from an automorphism of `𝔤`.
  have constants (i j k) : (D.c i j k).natAbs ≤ σ s :=
    (size.natAbs_le i j k).trans (σ.dim_le_size s)
  obtain ⟨a, aut, framed⟩ : ∃ a ∈ D.aut, (a • W).SpanSizeLE (σ (s + 12)) :=
    generators.exists_spanSizeLE constants (card := by simpa) (ad := D.ad ℚ)
      (ad_eq := fun _ => rfl) fun _ aut => isEndomorphism_of_mem_aut aut ℚ
  have image : a • ⁅W, W⁆ = ⁅a • W, a • W⁆ :=
    Submodule.map_bracket fun _ _ _ _ ↦ (isEndomorphism_of_mem_aut aut ℚ).mulVec_lie ..
  have small : (a • ⁅W, W⁆).SpanSizeLE (σ (s + 16)) :=
    image ▸ (size.mono (by small)).spanSizeLE_lie framed
  have den := calc
    D.den ⁅W, W⁆ = D.den (a • ⁅W, W⁆) := (isMorphism_of_mem_aut aut).den_smul.symm
    _ ≤ σ (s + 26) := D.den_le_of_spanSizeLE (size.mono (by small)) small
  exact ⟨⁅W, W⁆, ideal, den, moves⟩

end CongruenceTower

end HermitianDatum


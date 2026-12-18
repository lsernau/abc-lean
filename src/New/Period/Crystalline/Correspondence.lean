import Lib.Chevalley.Building.Contraction
import New.Period.Crystalline.Extension

/-!
# Maps of lattices induced by an element of the Levi subgroup

This file gives conditions under which a map between `ℤ_p`-lattices in a `p`-adic Lie algebra is
the action of a single automorphism. Let `𝔤 = 𝔤₋₁ + 𝔤₀ + 𝔤₁` be a split semisimple Lie algebra over
`ℤ` graded by a minuscule cocharacter `μ` (`MinusculeChevalleyLattice`), and `p` a large prime. Let
`G` be the group of automorphisms that preserve the conjugacy class of `μ`, `M` its Levi subgroup of
graded automorphisms, `exp z = exp (ad z)` the *translation* by `z ∈ 𝔤₋₁`, and `s = μ(p)⁻¹`. The
cosets `g o` of `o = G(ℤ_p)` are called *vertices*; they are hyperspecial vertices of the building.
Think of `g o` as the lattice `g (𝔤 ⊗ ℤ_p)`. A set `𝒮` of pairs of matrices is viewed as the graph
of a map `x₁ o ↦ x₂ o`.

Let `μ` vanish on no simple factor. Let the map be well defined and injective on the vertices
`g o` with a given *parent* `g s⁻¹ o` (`IsCompatiblePair`), send the orbit `M(ℚ_p) o` into itself,
and turn translation by `z` into translation by `f z`, with `f` linear. Then it is `g o ↦ a g o`
for one `a ∈ M(ℚ_p)` (`exists_mem_levi_inducing`): `f` extends from `𝔤₋₁` to such an `a`
(`Crystalline.Extension`), and each vertex is some `exp(z) m o` by Iwasawa's decomposition.
Such an `f` is found in a closed group of pairs, the stabiliser of `𝒮`, by taking limits of
conjugates by `s ^ N`, which multiply `𝔤₋₁` by `p ^ N` (`exists_forall_translation_mem`).
Read by `Crystalline.Gauss`.
-/

open Matrix LieLattice ChevalleyLattice Filter Topology PadicInt

noncomputable section

namespace MinusculeChevalleyLattice

variable {n d p : ℕ} [Fact p.Prime] {H : MinusculeChevalleyLattice n d}
  (good : H.IsLargeCharacteristic ℤ_[p])

local notation "𝐊" => Subring.generalLinear (Fin n) (PadicInt.subring p)
local notation "ι" => algebraMap ℤ_[p] ℚ_[p]
local notation "s" => stepDown H p
local notation "𝐆" => GL (Fin n) ℚ_[p] × GL (Fin n) ℚ_[p]
local notation "𝒢" => padicIntegralGroup p H
local notation "𝐌" => levi H.toChevalleyLattice ℚ_[p] H.μ
local notation "𝐭" z:max => (translation H (Prod.fst z), translation H (Prod.snd z))

include good

/-- For large `p` the group `G(ℤ_p) × G(ℤ_p)` is compact. -/
theorem isCompact_prod : IsCompact ((𝒢).prod 𝒢 : Set 𝐆) :=
  (isCompact_padicIntegralGroup good).prod (isCompact_padicIntegralGroup good)

/-! ### Closed groups of pairs -/

section

variable {Γ : Subgroup (GL (Fin n) ℚ_[p] × GL (Fin n) ℚ_[p])} (closed : IsClosed (SetLike.coe Γ))
  {δ} (step : δ ∈ Γ) (commute : Commute (H.stepDown p, H.stepDown p) δ)
  (unit : δ * (H.stepDown p, H.stepDown p) ∈ (H.padicIntegralGroup p).prod (H.padicIntegralGroup p))
include closed step commute unit

/-- Let `Γ` be a closed group of pairs of matrices over `ℚ_p`, with a member `δ` that commutes with
`(s, s)`, for `s = μ(p)⁻¹`, and satisfies `δ (s, s) ∈ G(ℤ_p) × G(ℤ_p)`. Then the pairs `(z₁, z₂)`
of vectors of `𝔤₋₁ ⊗ ℚ_p` with `(exp z₁, exp z₂) ∈ Γ` form a `ℚ_p`-subspace. -/
theorem exists_submodule_translation_mem_iff : ∃ W : Submodule ℚ_[p] _, ∀ z, z ∈ W ↔ 𝐭 z ∈ Γ := by
  let W : AddSubmonoid _ :=
    { carrier := {z | 𝐭 z ∈ Γ}
      zero_mem' := by simp [← Prod.one_eq_mk]
      add_mem' (ha : _ ∈ Γ) (hb : _ ∈ Γ) := by
        simpa [translation_add (good.map ι)] using mul_mem ha hb }
  refine ⟨{ W with smul_mem' c z hz := ?_ }, fun _ ↦ .rfl⟩
  -- A closed additive set is a `ℤ_p`-module. So the multiples by `p ^ N c` lie in it for large `N`.
  have := continuous_translation (H := H) (p := p)
  have integral (y : ℤ_[p]) : ι y • z ∈ W := denseRange_natCast.induction_on y
    (closed.preimage (f := fun y : ℤ_[p] ↦ 𝐭 (y.1 • z)) (by fun_prop))
    fun N ↦ by simpa [Nat.cast_smul_eq_nsmul] using nsmul_mem (S := W) hz N
  have large : ∀ᶠ N : ℕ in atTop, 𝐭 ((p ^ N • c) • z) ∈ Γ :=
    (IsRationalization.eventually_pow_smul_mem_range p ℤ_[p] c).mono fun N ⟨y, eq⟩ ↦ eq ▸ integral y
  -- Conjugation by `s⁻¹ ^ N` divides by `p ^ N`.
  have conj (N : ℕ) : 𝐭 (c • z) = (s, s)⁻¹ ^ N * 𝐭 ((p ^ N • c) • z) * ((s, s)⁻¹ ^ N)⁻¹ := by
    simp only [← zpow_natCast, _root_.inv_zpow', Prod.pow_mk, Prod.inv_mk, Prod.mk_mul_mk,
      stepDown_conj_translation]
    simp [smul_smul, NeZero.ne]
  exact (isCompact_prod good).mem_of_tendsto_conj closed (inv_mem step) commute.inv_inv
    (commute.symm.mul_inv ▸ inv_mem unit) large (tendsto_const_nhds.congr conj)

/-- **Translations in a closed group of pairs.** Put `s = μ(p)⁻¹` and `o = G(ℤ_p)`. Let the closed
group `Γ` have a member `δ` that commutes with `(s, s)` and satisfies
`δ (s, s) ∈ G(ℤ_p) × G(ℤ_p)`. Suppose that for each `y ∈ 𝔤₋₁ ⊗ ℤ_p` some `γ = (γ₁, γ₂) ∈ Γ` fixes
the pairs of vertices `δ ^ N (o, o)` for all `N ≥ 0` and has `γ₁ s o = exp(y) s o`. Then there is a
linear endomorphism `f` of `𝔤₋₁ ⊗ ℚ_p` with `(exp z, exp (f z)) ∈ Γ` for all `z`. -/
theorem exists_forall_translation_mem (moves : ∀ y : Fin d → ℤ_[p], ∃ γ ∈ Γ,
    (∀ N : ℕ, (δ ^ N)⁻¹ * γ * δ ^ N ∈ (𝒢).prod 𝒢) ∧
      s⁻¹ * ((H.translation (ι ∘ y))⁻¹ * γ.1) * s ∈ 𝒢) :
    ∃ f : Matrix _ _ ℚ_[p], ∀ z, 𝐭 (z, f *ᵥ z) ∈ Γ := by
  -- Each integral `y` is congruent modulo `p` to the first member of a pair in the subspace `W`.
  obtain ⟨W, mem_iff⟩ := exists_submodule_translation_mem_iff good closed step commute unit
  have near (y : Fin d → ℤ_[p]) : ∃ z, toZMod ∘ z = toZMod ∘ y ∧ ι ∘ z ∈ W.map (.fst ..) := by
    -- The conjugates of `γ` by the powers of `(s, s)` are integral. Divide `γ` by their limit.
    obtain ⟨γ, hγ, above, below⟩ := moves y
    simp only [commute.conj_pow_mem_iff unit] at above
    obtain ⟨z, m, hm, eq : γ.1 = _, tendsto⟩ := exists_eq_translation_mul good fun N ↦ (above N).1
    obtain ⟨z', m', -, eq' : γ.2 = _, tendsto'⟩ :=
      exists_eq_translation_mul good fun N ↦ (above N).2
    have levi : (m, m') ∈ Γ := (isCompact_prod good).mem_of_tendsto_conj closed step commute unit
      (.of_forall fun _ ↦ hγ) (tendsto.prodMk_nhds tendsto')
    have quotient : γ * (m, m')⁻¹ = 𝐭 (ι ∘ z, ι ∘ z') := Prod.ext (by simp [eq]) (by simp [eq'])
    -- As `m` fixes `s o`, so does `exp(z - y)`.
    have fixes : s⁻¹ * H.translation (ι ∘ (z - y)) * s ∈ 𝒢 := by
      simpa [eq, mul_assoc, (commute_stepDown hm.2).symm.left_comm, map_comp_sub,
        ← inv_translation_mul_translation (good.map ι)] using mul_mem below (inv_mem hm).1
    rw [conj_translation_mem_iff good, map_comp_sub, sub_eq_zero] at fixes
    exact ⟨z, fixes, _, (mem_iff _).2 (quotient ▸ mul_mem hγ (inv_mem levi)), rfl⟩
  -- For the basis vectors these first members are the rows of an invertible matrix `Z ≡ 1`.
  choose z congruent mem using fun i ↦ near ((1 : Matrix (Fin d) _ _) i)
  have one : (of z).map toZMod = 1 := (funext congruent).trans toZMod.mapMatrix.map_one
  have invertible : IsUnit ((of z).map ι) := (isUnit_of_map _ (one ▸ isUnit_one)).map (ι).mapMatrix
  -- So the first projection maps `W` onto the tangent space, and has a linear section.
  have onto : (LinearMap.fst .. ∘ₗ W.subtype).range = ⊤ := by
    rw [LinearMap.range_comp, W.range_subtype, eq_top_iff,
      ← (linearIndependent_row_iff_isUnit.2 invertible).span_eq_top_of_card_eq_finrank' (by simp)]
    exact Submodule.span_le.2 (Set.range_subset_iff.2 mem)
  obtain ⟨f, hf⟩ := LinearMap.exists_rightInverse_of_surjective _ onto
  refine ⟨(LinearMap.snd .. ∘ₗ W.subtype ∘ₗ f).toMatrix', fun x ↦ (mem_iff _).1 ?_⟩
  convert (f x).2 using 1
  exact Prod.ext congr($hf x).symm (by simp)

end

/-! ### Maps of lattices -/

variable (H) in
omit good in
/-- Put `Λ = 𝔤 ⊗ ℤ_p` and `s = μ(p)⁻¹`. A pair `(g₁, g₂)` of invertible matrices over `ℚ_p` is
*compatible* if `g₁ Λ = Λ` implies `g₂ ∈ G(ℤ_p)`, and if `g₁ s⁻¹ Λ = s⁻¹ Λ` and `g₂ Λ = Λ` together
imply `g₁ ∈ G(ℤ_p)`. Applied to `x⁻¹ w`, for two members `x`, `w` of a set of pairs, the first
clause implies that `x₁ Λ ↦ x₂ Λ` is a well defined map, the second that it is injective on the
lattices `g Λ` with a given *parent* `g s⁻¹ Λ` (for `PGL₂`: on the neighbours of a vertex of the
tree). The hypotheses use the open group `GL_n(ℤ_p)` and the conclusions its compact subgroup
`G(ℤ_p)`, so that the condition is closed. -/
def IsCompatiblePair (g : 𝐆) : Prop :=
  (g.1 ∈ 𝐊 → g.2 ∈ 𝒢) ∧ (s * g.1 * s⁻¹ ∈ 𝐊 → g.2 ∈ 𝐊 → g.1 ∈ 𝒢)

/-- The compatible pairs form a closed subset of `GL_n(ℚ_p) × GL_n(ℚ_p)`. -/
theorem isClosed_isCompatiblePair : IsClosed {g : 𝐆 | H.IsCompatiblePair g} := by
  have integral := (isCompact_padicIntegralGroup good).isClosed
  have converse : IsClosed {g : 𝐆 | g.2 ∈ 𝐊 → g.1 ∈ 𝒢} :=
    isClosed_imp (isOpen_generalLinear.preimage continuous_snd) (integral.preimage continuous_fst)
  exact .inter
    (isClosed_imp (isOpen_generalLinear.preimage continuous_fst) (integral.preimage continuous_snd))
    (isClosed_imp (isOpen_generalLinear.preimage (by fun_prop)) converse)

/-- Let `c` be a linear endomorphism of `𝔤₋₁ ⊗ ℚ_p`. If the pairs `(exp y, exp(c y))` are compatible
for all `y ∈ 𝔤₋₁ ⊗ ℚ_p`, then `c ∈ GL_d(ℤ_p)`, that is, `c` maps `𝔤₋₁ ⊗ ℤ_p` onto itself. This
matches the lattices in `exists_mem_levi_inducing`. -/
theorem exists_eq_map_of_isCompatiblePair {c : Matrix _ _ ℚ_[p]}
    (compatible : ∀ y, H.IsCompatiblePair (𝐭 (y, c *ᵥ y))) :
    ∃ u : GL (Fin d) ℤ_[p], c = u.1.map ι := by
  have source (y) : H.translation (ι ∘ y) ∈ 𝐊 :=
    padicIntegralGroup_le_generalLinear ((translation_mem_iff good).2 ⟨y, rfl⟩)
  -- As `c` maps integral vectors to integral vectors, it is an integral matrix `b`.
  obtain ⟨b, rfl⟩ : ∃ b : Matrix _ _ ℤ_[p], b.map ι = c := exists_map_eq_of_mulVec_comp _
    fun y ↦ (translation_mem_iff good).1 ((compatible _).1 (source y))
  -- Conjugation by `s⁻¹` divides by `p`. So `p` divides `y` exactly if `exp(y / p)` is integral.
  have divide (z) : s⁻¹ * H.translation z * s = H.translation ((p : ℚ_[p])⁻¹ • z) := by
    simpa using stepDown_conj_translation (H := H) (-1) z
  have dvd_iff (y) : toZMod ∘ y = 0 ↔ H.translation ((p : ℚ_[p])⁻¹ • ι ∘ y) ∈ 𝒢 := by
    rw [← divide, conj_translation_mem_iff good]
  -- Hence `b` is injective modulo `p`. Let `p` divide `b y`, and put `w = y / p`.
  have kernel (x) (zero : b.map toZMod *ᵥ x = 0) : x = 0 := by
    obtain ⟨y, rfl⟩ := (ZMod.ringHom_surjective toZMod).comp_left x
    let w := (p : ℚ_[p])⁻¹ • ι ∘ y
    -- Then `exp(b w)` is integral, and `exp w = s⁻¹ exp(y) s` fixes the parent. So `exp w` is
    -- integral.
    have image : H.translation (b.map ι *ᵥ w) ∈ 𝒢 := by
      rwa [mulVec_smul, ← RingHom.comp_mulVec, ← dvd_iff, RingHom.comp_mulVec]
    have parent : s * H.translation w * s⁻¹ ∈ 𝐊 := by
      simpa [w, ← divide, mul_assoc] using source y
    exact (dvd_iff y).2 ((compatible w).2 parent (padicIntegralGroup_le_generalLinear image))
  have unit : IsUnit (b.map toZMod) :=
    mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (mulVecLin _)).2 kernel)
  exact ⟨(isUnit_of_map _ unit).unit, rfl⟩

/-- **The map of vertices is induced by an automorphism.** View the set `𝒮` of pairs of matrices as
the graph of a map `x₁ o ↦ x₂ o` of vertices, `o = G(ℤ_p)`. Let `μ` vanish on no simple factor.
Suppose the following.
* The map is well defined, and injective on the vertices with a given parent: `x⁻¹ w` is compatible
  (`IsCompatiblePair`) for all `x, w ∈ 𝒮`.
* Each vertex `m o`, `m ∈ M(ℚ_p)`, is `x₁ o` for some `x ∈ 𝒮` with both members in `M(ℚ_p)`.
* Left multiplication by the pairs `(exp z, exp (f z))`, for a linear map `f`, sends `𝒮` into
  itself.

Then some `a ∈ M(ℚ_p)` induces the map: for each `g ∈ G(ℚ_p)` there is `x ∈ 𝒮` with `x₁ o = g o`
and `x₂ o = a g o`. -/
theorem exists_mem_levi_inducing {𝒮 : Set 𝐆}
    (compatible : ∀ x ∈ 𝒮, ∀ w ∈ 𝒮, H.IsCompatiblePair (x⁻¹ * w))
    (noncompact : H.compactPart ℚ_[p] H.μ = ⊥)
    (partner : ∀ m ∈ 𝐌, ∃ x ∈ (𝐌).prod 𝐌, x.1⁻¹ * m ∈ 𝒢 ∧ x ∈ 𝒮)
    {f : Matrix _ _ ℚ_[p]} (translate : ∀ z, ∀ x ∈ 𝒮, 𝐭 (z, f *ᵥ z) * x ∈ 𝒮) :
    ∃ a ∈ 𝐌, ∀ g ∈ H.conjClassStabilizer ℚ_[p], ∃ x ∈ 𝒮, x⁻¹ * (g, a * g) ∈ (𝒢).prod 𝒢 := by
  -- An element `m` of `M(ℚ_p)` conjugates `exp z` to `exp(m z)`.
  have conj {m} (hm : m ∈ 𝐌) (z) :
      H.translation (H.tangentBlock m.1 *ᵥ z) = m * H.translation z * m⁻¹ := by
    simp [mul_translation_eq_translation_mul (levi_le_parabolic_neg hm)]
  -- For a pair `x ∈ 𝒮` in `M(ℚ_p)`, the map `f` takes `x₁ (𝔤₋₁ ⊗ ℤ_p)` onto `x₂ (𝔤₋₁ ⊗ ℤ_p)`: the
  -- pair `(exp y, exp(x₂⁻¹ f x₁ y))` is a quotient of two members of `𝒮`.
  have block {x} (graded : x ∈ (𝐌).prod 𝐌) (mem : x ∈ 𝒮) :
      ∃ u : GL (Fin d) ℤ_[p], H.tangentBlock x.2⁻¹.1 * f * H.tangentBlock x.1.1 = u.1.map ι := by
    refine exists_eq_map_of_isCompatiblePair good fun y ↦ ?_
    let z := H.tangentBlock x.1.1 *ᵥ y
    have quotient : x⁻¹ * (𝐭 (z, f *ᵥ z) * x) = 𝐭 (y, H.tangentBlock x.2⁻¹.1 *ᵥ f *ᵥ z) :=
      Prod.ext (by simp [z, conj graded.1]) (by rw [conj (inv_mem graded.2)]; simp [mul_assoc])
    have pair := compatible x mem _ (translate z x mem)
    rw [quotient] at pair
    simpa only [← mulVec_mulVec] using pair
  -- So `f` is the action on `𝔤₋₁` of some `a ∈ M(ℚ_p)`.
  obtain ⟨a, ha, rfl⟩ := exists_mem_levi_tangentBlock_eq good noncompact fun m hm ↦
    (partner m hm).imp fun x ⟨graded, same, mem⟩ ↦ ⟨graded, same, block graded mem⟩
  -- By Iwasawa `g o = exp(z) m o = exp(z) x₁ o`. Also `a x₁ o = x₂ o`, as the lattices agree on
  -- `𝔤₋₁`.
  refine ⟨a, ha, fun g hg ↦ ?_⟩
  obtain ⟨z, m, hm, u, hu, rfl⟩ := exists_translation_mul_mul_eq good hg
  obtain ⟨x, graded, same, mem⟩ := partner m hm
  obtain ⟨_, eq⟩ := block graded mem
  have integral : x.2⁻¹ * a * x.1 ∈ 𝒢 := mem_padicIntegralGroup_of_tangentBlock good noncompact
    (mul_mem (mul_mem (inv_mem graded.2) ha) graded.1) ((tangentBlock_conj graded a).trans eq)
  have first : x.1⁻¹ * (m * u) ∈ 𝒢 := by simpa [mul_assoc] using mul_mem same hu
  have second : x.2⁻¹ * (a * (m * u)) ∈ 𝒢 := by simpa [mul_assoc] using mul_mem integral first
  -- Translate the pair `x` by `(exp z, a exp(z) a⁻¹)`. The translations cancel in the quotient.
  have translated : (H.translation z, a * H.translation z * a⁻¹) * x ∈ 𝒮 := by
    simpa only [conj ha] using translate z x mem
  exact ⟨_, translated, by simpa [mul_assoc] using first, by simpa [mul_assoc] using second⟩

end MinusculeChevalleyLattice

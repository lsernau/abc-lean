import Lib.Lie.Padic.Exponential
import Lib.Lie.Root.SubalgebraRoots
import Lib.Lie.Root.ZeroWeight
import Lib.Lie.Subalgebra.Generated
import Lib.Lie.Subalgebra.Reductive
import New.Period.GaloisImage.ShortGrading.Part
import New.Period.GaloisImage.ShortGrading.WeylInvariant

/-!
# The centraliser of a Cartan subalgebra that contains a short grading

This is the main file of `ShortGrading`. In the step Large orbits it shows that a Frobenius element
which is regular in the Galois Lie algebra stays regular in a larger algebra with the same
centraliser (`Denominator.Envelope.Existence`). Let `𝔤` be a complex semisimple Lie algebra and
`Z(V)` the centraliser of `V` in it. A *short grading* is an element `μ` with `ad μ` diagonalisable
and eigenvalues (degrees) among `-1, 0, 1`, such as a Hodge cocharacter. Let `𝔰, I ≤ 𝔤` be
semisimple, let `𝔰` normalise `I` with `I ∩ Z(𝔰) = 0`, and let a short grading act on `𝔰` as an
element `μ` that generates `𝔰` as an ideal. Then `J = I ∩ Z(𝔠)` is commutative, so a Cartan
subalgebra of `I`, for each Cartan subalgebra `𝔠` of `𝔰`
(`IsShortGenerator.isCartanIn_inf_centralizer`). An example is `𝔰𝔬(2 m - 1) ≤ 𝔰𝔬(2 m)`. Without `μ`
it fails: for `𝔰𝔩₃ ≤ 𝔰𝔩₈`, by the adjoint representation, `Z(𝔠)` contains an `𝔰𝔩₂`.

The Weyl group `W` of `𝔰` acts on `[J, J]`, where `J` is the part of weight zero of `I`
(`Lib.Lie.Root.ZeroWeight`).
For a root with the vectors `e`, `f`, the reflection acts as `1 - U` with `U = ad f ad e`, and it
fixes only what commutes with `e`. So `W` has no invariants `≠ 0`. As `μ` has no integer eigenvalue
on `𝔤` but `-1, 0, 1` (`Part`), vectors of degree one commute. So the action satisfies the relations
of `WeylInvariant`, which force the semisimple `[J, J]` to be zero.
-/

open Matrix ChevalleyLattice Submodule

noncomputable section

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {𝔰 𝔠 I : Submodule ℂ (Fin n → ℂ)} {μ : Fin n → ℂ}

variable (L 𝔰 μ) in
/-- A *short generator* of the subalgebra `𝔰`: an element `μ` that generates `𝔰` as an ideal and
acts on `𝔰` as a short grading of `𝔤`, like the part of a Hodge cocharacter in its Hodge ideal. -/
structure IsShortGenerator : Prop where
  /-- It generates `𝔰` as an ideal. -/
  adLieSpan_eq : 𝔰.adLieSpan (ℂ ∙ μ) = 𝔰
  /-- It has the brackets with `𝔰` of a grading of `𝔤` with degrees in `{-1, 0, 1}`. -/
  exists_sub_mem : ∃ ν, L.IsBoundedGrading 1 ν ∧ ν - μ ∈ 𝔰.centralizer

namespace IsShortGenerator

variable (short : L.IsShortGenerator 𝔰 μ) (h𝔰 : L.IsSemisimpleSubalgebra 𝔰)
include short

theorem mem : μ ∈ 𝔰 := short.adLieSpan_eq.le mem_adLieSpan

include h𝔰

/-- The inner automorphisms of `𝔰` permute its short generators. -/
theorem mulVec {g} (hg : g ∈ L.elementaryGroup 𝔰) : L.IsShortGenerator 𝔰 (g.1 *ᵥ μ) where
  adLieSpan_eq := (adLieSpan_mulVec h𝔰.ad_mem hg).trans short.adLieSpan_eq
  exists_sub_mem :=
    have ⟨_, graded, acts⟩ := short.exists_sub_mem
    ⟨_, graded.map (elementaryGroup_le_autGroup hg), mulVec_sub_mem_centralizer hg acts⟩

/-- A short generator has no integer eigenvalue on `𝔤` but `-1, 0, 1`. -/
theorem eq_zero_of_mem_degreePart {x k} (hx : x ∈ L.degreePart μ k) (large : 1 < |k|) : x = 0 := by
  -- The grading `ν` acts on `x` as `μ` does.
  obtain ⟨ν, graded, acts⟩ := short.exists_sub_mem
  have commutes : ⁅ν - μ, x⁆ = 0 := h𝔰.degreePart_le_kerAd graded short.mem acts (by grind) hx
  refine eq_zero_of_mem_degrees (S := {k}) (mem_degreePart.2 ?_) (graded.ge trivial)
  rw [← mem_degreePart.1 hx, ← sub_eq_zero, ← sub_lie, commutes]

end IsShortGenerator

namespace Frame

variable {m : ℕ} {F : L.Frame ℂ 𝔰 m} {i j : Fin m} {η : Fin F.H.rank → ℤ} {x z : Fin n → ℂ}

-- The centraliser of the Cartan subalgebra, the vectors `e`, `f` of a root and of its negative, a
-- coweight as a vector, the Cartan integers, and the map `U = ad f ad e`.
local notation "𝐉" => centralizer (cartan F)
local notation "𝐞" => Matrix.col (φ F)
local notation "𝐟" i:max => Matrix.col (φ F) (oppositeRoot (H F) i)
local notation "𝐡" => coweight F
local notation "⟪" i ", " j "⟫" => degree (H F) (coroot (H F) j) i
local notation "𝐔" => casimirTerm F

variable (F) in
/-- If `𝔰` has a short generator `μ`, then some coweight is one (in the proof, a conjugate of
`μ`). -/
theorem exists_isShortGenerator (short : L.IsShortGenerator 𝔰 μ) :
    ∃ η, L.IsShortGenerator 𝔰 (𝐡 η) := by
  obtain ⟨ν, graded, acts⟩ := short.exists_sub_mem
  obtain ⟨g, hg, η, rfl⟩ := F.exists_eq_conj_coweight short.mem graded acts
  exact ⟨η, by simpa [coweight_apply] using short.mulVec F.isSemisimpleSubalgebra (inv_mem hg)⟩

/-! ### Two roots of degree one -/

variable (short : L.IsShortGenerator 𝔰 (F.coweight η))
include short

/-- The Weyl group permutes the coweights that are short generators. -/
theorem isShortGenerator_apply (w : F.H.weylGroup) : L.IsShortGenerator 𝔰 (𝐡 (w η)) :=
  have ⟨_, hg, acts⟩ := F.exists_mem_elementaryGroup w
  acts η ▸ short.mulVec F.isSemisimpleSubalgebra hg

/-- Each root has the value `-1`, `0` or `1` on a coweight that is a short generator. -/
theorem mem_minuscule : η ∈ F.H.minuscule :=
  have ⟨_, graded, acts⟩ := short.exists_sub_mem
  F.abs_degree_le graded acts

/-- A root vector kills each vector whose degree it would move out of `{-1, 0, 1}`. -/
theorem col_lie_eq_zero {d} (hx : x ∈ L.degreePart (𝐡 η) d) (large : 1 < |F.H.degree η i + d|) :
    ⁅𝐞 i, x⁆ = 0 :=
  short.eq_zero_of_mem_degreePart F.isSemisimpleSubalgebra
    (lie_mem_degrees col_mem_degreePart hx) large

/-- Two root vectors whose degrees add up to a number outside `{-1, 0, 1}` commute. -/
theorem col_lie_col_lie_comm (large : 1 < |F.H.degree η i + F.H.degree η j|) :
    ⁅𝐞 i, ⁅𝐞 j, x⁆⁆ = ⁅𝐞 j, ⁅𝐞 i, x⁆⁆ := by
  rw [leibniz_lie, col_lie_eq_zero short col_mem_degreePart large, zero_lie, zero_add]

variable (hi : F.H.degree η i = 1) (hj : F.H.degree η j = 1) (hz : z ∈ F.cartan.centralizer)
include hi hj hz

/-- For roots `α`, `β` of degree one, `e_β f_β e_α = ⟨α, β^∨⟩ e_α` on `J`, as `e_β e_α = 0`. -/
theorem col_lie_opposite_lie_col_lie : ⁅𝐞 j, ⁅𝐟 j, ⁅𝐞 i, z⁆⁆⁆ = (⟪i, j⟫ : ℂ) • ⁅𝐞 i, z⁆ :=
  col_lie_opposite_lie (col_lie_mem hz i _)
    (col_lie_eq_zero short (col_lie_mem hz i η) (by simp [hi, hj]))

/-- Let the coweight `η` be a short generator of `𝔰`, and let `α`, `β` be roots (with the indices
`i`, `j` in the Chevalley basis) with `⟨α, η⟩ = ⟨β, η⟩ = 1`. Let `z ∈ 𝔤` commute with the Cartan
subalgebra and with the basis vectors of weight `α - β`. Then `U_α U_β z = ⟨α, β^∨⟩ U_α z`, where
`U_α = ad f_α ad e_α` (`casimirTerm`) for the basis vectors `e_α`, `f_α` of `α` and `-α`. -/
theorem casimirTerm_casimirTerm (kills : ∀ k, F.H.wt k = F.H.wt i - F.H.wt j → 𝐞 k ∈ L.kerAd z) :
    𝐔 i (𝐔 j z) = (⟪i, j⟫ : ℂ) • 𝐔 i z := by
  -- The vector `e_α` commutes with `e_β`, and on `z` with `f_β`, as `[e_α, f_β]` has the
  -- weight `α - β`.
  have weight (κ) : ⁅𝐞 i, 𝐟 j⁆ ∈ L.degreePart (𝐡 κ) ((F.H.wt i - F.H.wt j) ⬝ᵥ κ) :=
    lie_mem_degrees col_mem_degreePart col_mem_degreePart
      (by simp [degree, ← sub_eq_add_neg])
  have mixed : ⁅z, ⁅𝐞 i, 𝐟 j⁆⁆ = 0 := mem_of_weight
    (F.isSemisimpleSubalgebra.ad_mem _ (col_mem_range i) _ (col_mem_range _)) weight kills
  calc 𝐔 i (𝐔 j z) = ⁅𝐟 i, ⁅𝐞 j, ⁅𝐞 i, ⁅𝐟 j, z⁆⁆⁆⁆ := by
        rw [casimirTerm_eq (i := j) hz, casimirTerm_apply,
          col_lie_col_lie_comm short (j := j) (by simp [hi, hj])]
    _ = ⁅𝐟 i, ⁅𝐞 j, ⁅𝐟 j, ⁅𝐞 i, z⁆⁆⁆⁆ := by
        rw [leibniz_lie (𝐞 i), lie_eq_zero_comm.1 mixed, zero_add]
    _ = (⟪i, j⟫ : ℂ) • 𝐔 i z := by
        rw [col_lie_opposite_lie_col_lie short hi hj hz, lie_smul, casimirTerm_apply]

/-- For roots `α ≠ β` of degree one, the maps `U = ad f ad e` have no common eigenvector of weight
zero for the eigenvalue two. So no vector `≠ 0` is negated by both reflections `1 - U`. -/
theorem eq_zero_of_casimirTerm_eq_two_smul (ne : i ≠ j) (left : 𝐔 i z = (2 : ℂ) • z)
    (right : 𝐔 j z = (2 : ℂ) • z) : z = 0 := by
  -- Let `α` be the longer root, so that `p = ⟨β, α^∨⟩ ≤ 1`, and put `q = ⟨α, β^∨⟩`.
  wlog long : ⟪j, i⟫ ≤ 1 generalizing i j
  · exact this hj hi ne.symm right left <|
      ((le_total ..).imp (degree_coroot_le_one ne.symm) (degree_coroot_le_one ne)).resolve_left long
  -- If `4 = (2 - p) q`, then the angle is acute, so `p = 1` and `q = 4`. But `q ≤ 3`.
  have ne_four : 4 ≠ (2 - ⟪j, i⟫) * ⟪i, j⟫ := fun eq ↦ by
    have pos : 0 < ⟪i, j⟫ := by nlinarith
    have acute : 0 < ⟪j, i⟫ := by rwa [← form_coroot_pos_iff, form_comm, form_coroot_pos_iff]
    rw [show ⟪j, i⟫ = 1 by omega] at eq
    linarith [le_of_abs_le (F.H.abs_degree_coroot_le_three j i)]
  -- Put `w = f_β e_α z`. Then `e_α w = 0`, as `2 α - β` has the degree `p - 3` for `s_α η`.
  have two : ⟪i, i⟫ = 2 := degree_coroot_self (wt_ne_zero_of_degree_eq_one hi)
  let w := ⁅𝐟 j, ⁅𝐞 i, z⁆⁆
  have weight (κ) : w ∈ L.degreePart (𝐡 κ) (F.H.degree κ i - F.H.degree κ j) :=
    lie_mem_degrees col_mem_degreePart (col_lie_mem hz i κ)
  have highest : ⁅𝐞 i, w⁆ = 0 :=
    col_lie_eq_zero (isShortGenerator_apply short (F.H.reflection i)) (weight _)
      (by grind [degree_reflection])
  -- Vectors of the same degree `± 1` commute. So `f_α w = 2 f_β z`, and
  -- `4 e_α z = (2 - p) q e_α z`.
  rw [casimirTerm_apply] at left
  rw [casimirTerm_eq hz] at right
  have upper (x) : ⁅𝐞 j, ⁅𝐞 i, x⁆⁆ = ⁅𝐞 i, ⁅𝐞 j, x⁆⁆ :=
    col_lie_col_lie_comm short (by simp [hi, hj])
  have lower : ⁅𝐟 i, w⁆ = (2 : ℂ) • ⁅𝐟 j, z⁆ := by
    rw [col_lie_col_lie_comm short (by simp [hi, hj]), left, lie_smul]
  have braid := calc
    (4 : ℂ) • ⁅𝐞 i, z⁆ = ⁅𝐞 j, ⁅𝐞 i, ⁅𝐟 i, w⁆⁆⁆ := by norm_num [lower, upper, right, smul_smul]
    _ = (2 - ⟪j, i⟫ : ℂ) • ⁅𝐞 j, w⁆ := by simp [col_lie_opposite_lie (weight _) highest, two]
    _ = ((2 - ⟪j, i⟫) * ⟪i, j⟫ : ℂ) • ⁅𝐞 i, z⁆ := by
      rw [col_lie_opposite_lie_col_lie short hi hj hz, smul_smul]
  -- The two factors differ, so `e_α z = 0` and `2 z = U_α z = 0`.
  have zero : ⁅𝐞 i, z⁆ = 0 := by_contra fun ne ↦ ne_four (mod_cast smul_left_injective ℂ ne braid)
  simpa [zero] using left.symm

omit hi hj hz

/-- **The part of weight zero is commutative.** Let `J` be the centraliser in `𝔤` of the Cartan
subalgebra of `𝔰`. Let some coweight generate `𝔰` as an ideal and act on it as a grading of `𝔤` with
degrees in `{-1, 0, 1}` (`short`). Let `𝔰` normalise the subalgebra `I`, with `I ∩ Z(𝔰) = 0`. If
`[I ∩ J, I ∩ J]` is semisimple, then it is zero: `I ∩ J` lies in its own centraliser. -/
theorem inf_le_centralizer (hI : I.IsSubalgebra) (keeps : 𝔰 ≤ I.normalizer)
    (free : Disjoint I 𝔰.centralizer) (semisimple : L.IsSemisimpleSubalgebra ⁅I ⊓ 𝐉, I ⊓ 𝐉⁆) :
    I ⊓ 𝐉 ≤ (I ⊓ 𝐉).centralizer := by
  -- Each root is nonzero on a conjugate of `η`, so `e² = 0` on `J`, and `W` acts on
  -- `K = [I ∩ J, I ∩ J]`.
  have small (i) (root : F.H.wt i ≠ 0) (z) (hz : z ∈ 𝐉) : ⁅𝐞 i, ⁅𝐞 i, z⁆⁆ = 0 := by
    obtain ⟨w, moved⟩ :=
      exists_degree_apply_ne_zero (F.compactPart_eq_bot short.adLieSpan_eq) root
    exact col_lie_eq_zero (isShortGenerator_apply short w) (col_lie_mem hz i _) (by grind)
  let K := semisimple.ad_mem.toLieSubalgebra
  obtain ⟨ρ, map_lie, acts⟩ := exists_representation small hI keeps (K := K) rfl
  have mem (z : K) : z.1 ∈ I ⊓ 𝐉 := lie_le_iff.2 (hI.inf isSubalgebra_centralizer) z.2
  -- If a reflection fixes `z`, then `U z = 0` and `2 e z = e U z = 0`.
  have kills (i z) (fixed : ρ (F.H.reflection i) z = z) : ⁅z.1, 𝐞 i⁆ = 0 := by
    have zero : 𝐔 i z.1 = 0 := by simp [← acts, fixed]
    simpa [zero, lie_eq_zero_comm] using (col_lie_casimirTerm small (mem z).2 i).symm
  -- So an invariant of `W` commutes with `𝔰`, and is zero.
  have none : ρ.invariants = ⊥ := eq_bot_iff.2 fun z fixed ↦ Subtype.ext <|
    free.le_bot ⟨(mem z).1, (F.le_iff (V := L.kerAd z.1)).2 fun i ↦ kills i z (fixed _)⟩
  -- The action is short, as the two relations are those of the maps `U`.
  have action : IsShortAction ρ {ν | L.IsShortGenerator 𝔰 (𝐡 ν)} :=
    { apply_mem w ν hν := isShortGenerator_apply hν w
      subset_minuscule ν := mem_minuscule
      compactPart_eq_bot ν hν := F.compactPart_eq_bot hν.adLieSpan_eq
      map_lie
      apply_apply ν hν i j z hi hj fixed := by
        have product : 𝐔 i (𝐔 j z.1) = (⟪i, j⟫ : ℂ) • 𝐔 i z.1 := casimirTerm_casimirTerm hν hi hj
          (mem z).2 fun k hk ↦ kills k z (fixed k hk)
        simpa [Subtype.ext_iff, acts, ← Int.cast_smul_eq_zsmul ℂ, -LinearMap.sub_apply]
      eq_zero ν hν i j z ne hi hj left right := Subtype.ext <|
        eq_zero_of_casimirTerm_eq_two_smul hν hi hj (mem z).2 ne
          (by simp [← acts, left, two_smul]) (by simp [← acts, right, two_smul]) }
  -- Hence `K = 0`.
  have := semisimple.isKilling
  have : Subsingleton K := action.subsingleton_of_invariants_eq_bot short none
  exact fun x hx z hz ↦ congr($(Subsingleton.elim (α := K) ⟨_, lie_mem_lie hx hz⟩ 0).1)

end Frame

/-! ### Cartan subalgebras of larger subalgebras -/

/-- If `𝔠` normalises `I`, then the orthogonal projection onto `I` maps `Z(𝔠)` into itself. -/
theorem proj_mem_centralizer (normal : 𝔠 ≤ I.normalizer) (central : μ ∈ 𝔠.centralizer) :
    L.proj I *ᵥ μ ∈ 𝔠.centralizer :=
  mem_centralizer_iff.2 fun c hc ↦
    (proj_mem_inf_kerAd (normal hc) (mem_centralizer_iff.1 central c hc)).2

/-- **The centraliser in `I` of a Cartan subalgebra of `𝔰` is a Cartan subalgebra of `I`.** Let `𝔰`
and `I` be semisimple subalgebras of the semisimple `𝔤` such that `𝔰` normalises `I` and
`I ∩ Z(𝔰) = 0`, where `Z` is the centraliser in `𝔤`. Let some `μ` generate `𝔰` as an ideal and have
the brackets with `𝔰` of a grading of `𝔤` with degrees in `{-1, 0, 1}` (`IsShortGenerator`). Then
`I ∩ Z(𝔠)` is a Cartan subalgebra of `I` for each Cartan subalgebra `𝔠` of `𝔰`. -/
theorem IsShortGenerator.isCartanIn_inf_centralizer (short : L.IsShortGenerator 𝔰 μ)
    (hL : L.IsKilling) (h𝔰 : L.IsSemisimpleSubalgebra 𝔰) (cartan : L.IsCartanIn 𝔰 𝔠)
    (hI : L.IsSemisimpleSubalgebra I) (keeps : 𝔰 ≤ I.normalizer)
    (free : Disjoint I 𝔰.centralizer) : L.IsCartanIn I (I ⊓ 𝔠.centralizer) := by
  -- It is the centraliser `J` in `I` of one semisimple element. So it suffices that `J` is
  -- commutative, and `[J, J]` is semisimple.
  set J := I ⊓ 𝔠.centralizer
  obtain ⟨a, ha, general⟩ := cartan.exists_kerAd_eq
  have eq : I ⊓ L.kerAd a = J := congrArg _ general
  have normal : a ∈ I.normalizer := keeps (cartan.le ha)
  suffices J ≤ J.centralizer from
    eq ▸ hI.isCartanIn_inf_ker (cartan.isSemisimple a ha) normal (by rwa [eq])
  have regular : (L.killing ℂ).NondegenerateOn J :=
    eq ▸ hL.nondegenerateOn_inf_kerAd hI.nondegenerate (cartan.isSemisimple a ha) normal
  have semisimple : L.IsSemisimpleSubalgebra ⁅J, J⁆ :=
    (reductive_of_nondegenerateOn (hI.ad_mem.inf isSubalgebra_centralizer) regular).1
  -- Take a Chevalley basis through `𝔠` and a coweight that is a short generator.
  obtain ⟨F, rfl⟩ := cartan.exists_cartan_eq h𝔰
  obtain ⟨η, hη⟩ := F.exists_isShortGenerator short
  exact F.inf_le_centralizer hη hI.ad_mem keeps free semisimple

end LieLattice

import Lib.Birational.Adjunction
import Lib.Elimination.Variety.Component
import Lib.Elimination.Coordinates.Frame

/-!
# Vectors of functions with bounded poles are spanned by vectors of bounded size

This file shows that the global sections of a vector bundle of bounded complexity are spanned by
sections of bounded complexity, in the language of a function field `K / k` of characteristic zero
with generators `X`. A function is *small*, of *level* `s`, if it has an equation of degree and
height bounded by `σ s` over a transcendence basis in `X` and given constants `𝔠`, for a fast
growing sequence `σ` (`smallFunctions`). The generators have level `s`: they are boundedly many,
and small
(`IsSmallModel`). At each valuation ring `O ⊇ k` let the vector of functions `θ` have products
`θ ⬝ᵥ m ∈ O` with a basis of small vectors `m` (a local trivialisation), so that its entries are
`O`-linear combinations of small functions.

Such a `θ` is a `k`-linear combination of vectors `ψ` of small functions whose poles are bounded by
those of `θ` (`IsSmallModel.mem_span_of_forall_mem_span`): each `O` has a *twin* `V`, a ring with
the same small members, such that `θ ⬝ᵥ m ∈ V` implies `ψ ⬝ᵥ m ∈ O` for small `m`
(`HasNoMorePoles`). A small trivialisation at `V` is one at `O`, so the `ψ` are sections. The proof
expands `θ` in small vectors and takes a twin whose centre has small equations. If poles cancel
there, this relation between residues shortens the expansion, and one repeats.
`Lib.Pluricanonical.SmallForms` applies this to pluricanonical forms.

Reference: Seidenberg, Constructions in algebra, 1974; cf. Bierstone, Grigoriev, Milman, Włodarczyk,
Effective Hironaka resolution and its complexity, 2011.
-/

open Set Size Submodule Module IntermediateField

namespace FunctionField.AffineModel

variable {k K : Type} [Field k] {𝔠 : Finset k} [Field K] [Algebra k K] {ν : Type} [Finite ν]
  {X : AffineModel k K ν 𝔠} {σ : GrowthScale} {s : ℕ} {O : ValuationSubring K} {f : K}
  {ρ : Type} [Fintype ρ] {θ : ρ → K}

variable (k) in
/-- The vector of functions `ψ` has no more poles than `θ`, when tested against vectors `m` with
entries in the set `T`: each valuation ring `O ⊇ k` has a *twin* `V ⊇ k`, a ring with the same
members in `T`, such that `θ ⬝ᵥ m ∈ V` implies `ψ ⬝ᵥ m ∈ O`. For `T = K` the twin is `O` itself. A
local trivialisation with entries in `T` in which `θ` is regular at `V` makes `ψ` regular at `O`. -/
def HasNoMorePoles (T : Set K) (ψ θ : ρ → K) : Prop :=
  ∀ O : ValuationSubring K, O.IsOver k → ∃ V : ValuationSubring K, V.IsOver k ∧ T ∩ V = T ∩ O ∧
    ∀ m : ρ → K, (∀ i, m i ∈ T) → θ ⬝ᵥ m ∈ V → ψ ⬝ᵥ m ∈ O

namespace IsSmallModel

variable [CharZero k] (hX : X.IsSmallModel σ s)
include hX

section Absorbs

variable (hσ : σ.Absorbs id)
include hσ

/-! ### Functions with poles of bounded order -/

/-- Functions with poles of bounded order are polynomials of bounded degree in the coordinates, up
to one factor. A function has *level* `s` (`smallFunctions`) if it has an equation of degree and
logarithmic height at most `σ s`, a term of a fast growing sequence. In characteristic zero and for
coordinates of level `s`, there is `c ≠ 0` of level `s + 60` such that `c f` is a polynomial over
`k` of degree at most `σ (s + 47)` in the coordinates, for each `f` that at every valuation ring `O`
over `k` is an `O`-linear combination of functions of level `s`. -/
theorem exists_mul_mem_smallPolyValues : ∃ c ∈ X.smallFunctions σ (s + 60), c ≠ 0 ∧
    ∀ f, (∀ O : ValuationSubring K, O.IsOver k → f ∈ span O (X.smallFunctions σ s)) →
      c * f ∈ smallPolyValues (σ (s + 47)) (algebraMap k K '' univ ∪ range X.x) := by
  -- There are few functions of level `s`.
  cases nonempty_fintype ν
  obtain ⟨Φ, hΦ⟩ := X.finite_smallFunctions.exists_finset_coe
  have few : Φ.card ≤ σ (s + 6) := by simpa using hX.ncard_le hσ hΦ.le
  -- So they have one denominator `c`, a small polynomial in the parameters.
  obtain ⟨c, small : c ∈ smallPolyValues (σ (s + 34)) _, ne, clears⟩ :=
    exists_mul_mem_smallPolyValues_of_mem_span X.adjoin_x hX.card_le hX.x_mem X.basis.1 hσ
      (range_comp_subset_range ..) few hΦ.le
  refine ⟨c, by small, ne, fun f bound ↦ ?_⟩
  have polynomial : c * f ∈ smallPolyValues (σ (s + 38)) _ := clears f (hΦ ▸ bound)
  exact mem_smallPolyValues_of_le polynomial (by omega)

/-- A function with poles of bounded order is a combination of functions of bounded degree and
height. Let `k` have characteristic zero and the coordinates level `s`. If at every valuation ring
`O` over `k` the function `f` is an `O`-linear combination of functions with equations of degree and
logarithmic height at most `σ s`, then it is a `k`-linear combination of functions with the bound
`σ (s + 80)`. -/
theorem mem_span_smallFunctions
    (bound : ∀ O : ValuationSubring K, O.IsOver k → f ∈ span O (X.smallFunctions σ s)) :
    f ∈ span k (X.smallFunctions σ (s + 80)) := by
  -- Expand the polynomial `P = c f` into monomials `a`, and divide by `c`.
  obtain ⟨c, c_small, c_ne, clears⟩ := hX.exists_mul_mem_smallPolyValues hσ
  obtain ⟨P, hP, eq : P.aeval X.x = c * f⟩ :=
    mem_smallPolyValues_iff_exists_aeval.1 (clears f bound)
  have monomials : c * f ∈ span k (smallPolyValues (σ (s + 47)) (range X.x)) :=
    eq ▸ aeval_mem_span_smallPolyValues (totalDegree_le_of_mem_smallPolysOver hP)
  have quotient (a) (ha : a ∈ smallPolyValues (σ (s + 47)) (range X.x)) :
      c⁻¹ * a ∈ X.smallFunctions σ (s + 80) := by
    small [smallPolyValues_subset_smallPolyRoots hσ (by small [hX.x_mem]) ha]
  simpa [c_ne] using mapsTo_span (f := LinearMap.mulLeft k c⁻¹) quotient monomials

/-! ### Removing the vectors with too many poles -/

open MvPolynomial in
/-- **A valuation ring can be replaced by a place whose values have linear relations of bounded
height.** A function has level `s` if it has an equation of degree and logarithmic height at most
`σ s`. Let `k` have characteristic zero and the coordinates level `s`. For `O ⊇ k` there is a place
whose ring has the same members of level `s` as `O`, such that the `k`-linear relations between up
to `σ (s + 132)` of their values are spanned by relations whose coefficients have level
`s + 202`. -/
theorem exists_placeOver_hasSmallLinearRelations (hO : O.IsOver k) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra k R) (π : PlaceOver k K R),
      X.smallFunctions σ s ∩ π.ring = X.smallFunctions σ s ∩ O ∧
      HasSmallLinearRelations (σ (s + 132))
        (algebraMap k K ⁻¹' X.smallFunctions σ (s + 202))
        (π.toSpecialization '' (X.smallFunctions σ s ∩ π.ring)) := by
  -- Let `y` be the residues of the members `Y` of level `s + 2`. Some small family `z` has the same
  -- small equations.
  obtain ⟨R, _, _, π₀, rfl⟩ := exists_placeOver_ring_eq hO
  set Y := X.smallFunctions σ (s + 2) ∩ π₀.ring
  have : Fintype Y := (X.finite_smallFunctions.inter_of_left π₀.ring).fintype
  have card : Fintype.card Y ≤ σ (s + 8) := by simpa using hX.ncard_le hσ inter_subset_left
  let y : Y → R := π₀.toSpecialization ∘ (↑)
  let U := smallPolyRoots (σ (s + 131)) (𝔠 : Set k)
  obtain ⟨Ω, _, _, _, z, family : IsSmallFamily σ (s + 129) U (range z),
      same : ∀ P ∈ smallPolysOver (σ (s + 119)) U Y, aeval y P = 0 ↔ aeval z P = 0⟩ :=
    exists_isSmallFamily_aeval_eq_zero_iff (s := s + 119) (by small) U y
  -- It satisfies the small equations of `Y` itself, and these cut out the locus of `Y`. So `z` is a
  -- specialization of `Y`, induced by a place `π`.
  have residues : SpecializesOver k ((↑) : Y → K) y := π₀.specializesOver fun a ↦ a.2.2
  have above : SpecializesOver k ((↑) : Y → K) z :=
    (hX.isSmallFamily hσ inter_subset_left).specializesOver hσ (by small) Subtype.range_coe.le
      fun P small root ↦ (same P small).1 (residues P root)
  obtain ⟨π, hπ : ∀ a : Y, a.1 ∈ π.ring ∧ π.toSpecialization a = z a⟩ := above.exists_placeOver
  -- The members of `Y` are finite at `π`. Conversely, if `a` has a pole at `π₀`, then `b = 1 / a`
  -- has the value zero there, so also at `π`, and `a` has a pole at `π`.
  have level : X.smallFunctions σ s ⊆ X.smallFunctions σ (s + 2) := smallFunctions_mono le_self_add
  have twin : X.smallFunctions σ s ∩ π.ring = X.smallFunctions σ s ∩ π₀.ring := by
    refine inter_eq_inter_iff_left.2 ⟨fun a ⟨small, mem⟩ ↦ (hπ ⟨a, level small, mem⟩).1,
      fun a ⟨small, mem⟩ ↦ by_contra fun pole ↦ ?_⟩
    obtain ⟨inv_mem, residue⟩ := π₀.inv_mem_and_eq_zero pole
    let b : Y := ⟨a⁻¹, inv_mem_smallPolyRoots small, inv_mem⟩
    have value : z b = 0 := by simpa [y, b, residue] using same (.X b) (by small)
    have ne : a ≠ 0 := (ne_of_mem_of_not_mem π₀.ring.zero_mem pole).symm
    exact π.toSpecialization.map_ne_zero (hπ b).1 (by simpa [b] using mem) (inv_ne_zero ne)
      ((hπ b).2.trans value)
  -- The values at `π` are coordinates of `z`, a small family, so they have small relations.
  have values : π.toSpecialization '' (X.smallFunctions σ s ∩ π.ring) ⊆ range z := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨a, level ha.1, (twin.le ha).2⟩, (hπ _).2.symm⟩
  have coefficients :
      smallPolyRoots (σ (s + 182)) U ⊆ algebraMap k K ⁻¹' X.smallFunctions σ (s + 202) :=
    fun c hc ↦ image_smallPolyRoots_subset
      ⟨c, mem_smallPolyRoots_of_subset_smallPolyRoots hσ hc le_rfl, rfl⟩
  exact ⟨_, _, _, π, twin, (family.hasSmallLinearRelations hσ (by omega)).mono coefficients
    (values.trans fun _ ↦ mem_smallPolyValues_of_mem)⟩

/-- **Vectors with too many poles can be eliminated from an expansion.** A vector has *level* `s` if
its entries have equations of degree and height bounded by `σ s` over the transcendence basis and
the constants `𝔠`. Let `k` have
characteristic zero and the coordinates level `s`. Let `θ` be a `k`-linear combination of vectors
`G j` of level `s`, `j ∈ ι`, with `#ι` and the number of entries at most `σ s`, and let `T` be a set
of functions of level `s`. Then `θ` is a combination of vectors `ψ` of level `t ≥ s + 300 #ι` with
no more poles: each valuation ring `O ⊇ k` has a twin `V`, a ring with the same members in `T`, such
that `θ ⬝ᵥ m ∈ V` implies `ψ ⬝ᵥ m ∈ O` for all `m` with entries in `T`. Each elimination costs `300`
levels. -/
theorem mem_span_dotProduct_mem_of_mem_span {T : Set K} (hT : T ⊆ X.smallFunctions σ s)
    {ι : Type} [Fintype ι] {G : ι → ρ → K} (card_ρ : Fintype.card ρ ≤ σ s)
    (card_ι : Fintype.card ι ≤ σ s) (G_small : ∀ j i, G j i ∈ X.smallFunctions σ s)
    (spanned : θ ∈ span k (range G)) {t : ℕ} (le : s + 300 * Fintype.card ι ≤ t) :
    θ ∈ span k {ψ | (∀ i, ψ i ∈ X.smallFunctions σ t) ∧ HasNoMorePoles k T ψ θ} := by
  -- Induct on `#ι`. If the vectors `G j` do not serve, one of them, `G g`, fails at some ring `O`.
  induction eq : Fintype.card ι using Nat.strong_induction_on generalizing s ι with
    | ind _ shorter => ?_
  subst eq
  by_cases! serves : ∀ j, HasNoMorePoles k T (G j) θ
  · refine span_mono ?_ spanned
    rintro _ ⟨j, rfl⟩
    exact ⟨fun i ↦ by small, serves j⟩
  obtain ⟨g, O, hO, fails⟩ : ∃ g, ∃ O : ValuationSubring K, O.IsOver k ∧
      ∀ V : ValuationSubring K, V.IsOver k → T ∩ V = T ∩ O →
        ∃ m, (∀ i, m i ∈ T) ∧ θ ⬝ᵥ m ∈ V ∧ G g ⬝ᵥ m ∉ O := by
    simpa only [HasNoMorePoles, not_forall, not_exists, not_and, exists_prop] using serves
  -- Take as the twin the ring of a place `π` with small relations. Some `G g ⬝ᵥ m` has a pole.
  obtain ⟨R, _, _, π, twin, small_relations⟩ :=
    (hX.mono (s.le_add_right 50)).exists_placeOver_hasSmallLinearRelations hσ hO
  obtain ⟨m, hm, regular, pole_O⟩ :=
    fails π.ring π.algebraMap_mem (inter_eq_inter_mono_left twin (by small))
  have m_small (i) : m i ∈ X.smallFunctions σ s := hT (hm i)
  -- Write `θ = ∑ c j • G j`, and let `y l` have the highest pole at `π` among the `y j = G j ⬝ᵥ m`:
  -- the ratios `y j / y l` lie in the ring `V` of `π`, and `1 / y l` vanishes at `π`.
  classical
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun k).1 spanned
  set V := π.ring
  let y (j) := ∑ i, G j i * m i
  have y_small (j) : y j ∈ X.smallFunctions σ (s + 40) := by small
  have pole : y g ∉ V := fun mem ↦ pole_O (twin.le ⟨by small, mem⟩).2
  obtain ⟨l, ne, largest⟩ := exists_inChart (x := y) (fun zero ↦ pole (by simp [zero])) V
  have large : y l ∉ V := fun mem ↦ pole (by simpa [ne] using mul_mem (largest g) mem)
  obtain ⟨inverse, zero⟩ := π.inv_mem_and_eq_zero large
  -- The pole cancels, so `c` is a relation between the values `r` of the ratios.
  have ratio (j) : y j / y l ∈ X.smallFunctions σ (s + 50) ∩ V := ⟨by small, largest j⟩
  let r (j) := π.toSpecialization (y j / y l)
  have quotient : ∑ j, c j • (y j / y l) = (∑ j, c j • G j) ⬝ᵥ m * (y l)⁻¹ := by
    simp only [sum_dotProduct, smul_dotProduct, Finset.sum_mul, smul_mul_assoc, div_eq_mul_inv]
    rfl
  have relation : ∑ j, c j • r j = 0 := by
    rw [← π.isAlgHomOn.map_sum_smul c fun j _ ↦ largest j, quotient,
      π.isAlgHomOn.map_mul regular inverse, zero, mul_zero]
  -- The space `N` of all relations is proper, as `r l = 1`, and it is spanned by small ones.
  let N := (Fintype.linearCombination k r).ker
  have proper : N ≠ ⊤ := fun top ↦ by simpa [N, r, ne] using top.ge (mem_top (x := Pi.single l 1))
  have generated : N.IsSpannedBy fun d ↦ ∀ j, algebraMap k K (d j) ∈ X.smallFunctions σ (s + 252) :=
    small_relations.isSpannedBy_ker (by small) fun j ↦ ⟨_, ratio j, rfl⟩
  -- So the `∑ d j • G j`, for `d` in a basis `B` of small relations, give a shorter expansion.
  obtain ⟨B, mem, spans, -⟩ := generated.exists_basis
  let L := Fintype.linearCombination k G
  have fewer : Fintype.card (Fin (finrank k N)) < Fintype.card ι := by
    simpa using finrank_lt proper
  have small (j i) : L (B j) i ∈ X.smallFunctions σ (s + 300) := by
    simpa [L, Fintype.linearCombination_apply, Algebra.smul_def] using by small [mem j]
  have expansion : L c ∈ span k (range (L ∘ B)) :=
    range_comp .. ▸ apply_mem_span_image_of_mem_span L (spans.ge relation)
  -- The induction hypothesis applies at level `s + 300`.
  have budget : s + 300 + 300 * Fintype.card (Fin (finrank k N)) ≤ t := by omega
  exact shorter _ fewer (hX.mono (s.le_add_right 300)) (hT := by small)
    (card_ρ := by small) (card_ι := by small [fewer.le.trans card_ι]) small expansion budget rfl

end Absorbs

variable (hσ : σ.Absorbs (ack 4))
include hσ

open Matrix in
/-- **A vector with poles of bounded order is spanned by vectors of bounded degree and height with
no more poles.** A function has level `s` if it has an equation of degree and height bounded by
`σ s`. Let `k` have characteristic zero and the coordinates level `s`. Let `θ` have at most `σ s`
entries, which at each valuation ring `O` over `k` are `O`-linear combinations of functions of level
`s + 30`. (This holds if `θ ᵥ* N` is integral for an invertible matrix `N` of level `s`, a local
trivialisation of a bundle: its inverse has level `s + 30`.) Then `θ` is a `k`-linear combination of
vectors `ψ` of level `s + 240` whose poles are bounded by those of `θ`: each `O` has a twin `V`,
with the same members of level `s`, such that `θ ⬝ᵥ m ∈ V` implies `ψ ⬝ᵥ m ∈ O` for `m` of level
`s`. By `hσ`, a tower of `σ s` twos is below `σ (s + 1)`. -/
theorem mem_span_of_forall_mem_span (card : Fintype.card ρ ≤ σ s)
    (bound : ∀ O : ValuationSubring K, O.IsOver k →
      ∀ i, θ i ∈ span O (X.smallFunctions σ (s + 30))) :
    θ ∈ span k {ψ | (∀ i, ψ i ∈ X.smallFunctions σ (s + 240)) ∧
      HasNoMorePoles k (X.smallFunctions σ s) ψ θ} := by
  -- Expand `θ` in small vectors, and eliminate those with too many poles. The set `Φ` of functions
  -- of level `s + 110` spans the entries of `θ`. Start from the vectors `G₀` with one entry in `Φ`,
  -- at most `d` in number.
  classical
  let Φ := X.smallFunctions σ (s + 110)
  have entries (i) : θ i ∈ span k Φ :=
    (hX.mono (s.le_add_right 30)).mem_span_smallFunctions hσ.id_of_ack (bound · · i)
  have : Fintype Φ := X.finite_smallFunctions.fintype
  let G₀ (j : ρ × Φ) : ρ → K := Pi.single j.1 j.2
  let d := σ (s + 120)
  have few : Fintype.card (ρ × Φ) ≤ d := by
    simpa using by small [hX.ncard_le hσ.id_of_ack (subset_refl Φ)]
  have spanned₀ : θ ∈ span k (range G₀) := by
    rw [← Finset.univ_sum_single θ]
    exact sum_mem fun i _ ↦ mapsTo_span (f := LinearMap.single k (fun _ ↦ K) i)
      (fun a ha ↦ mem_range_self (f := G₀) (i, ⟨a, ha⟩)) (entries i)
  -- Up to `d` eliminations are too many for the scale `σ`, so count them on a slower scale `τ`.
  -- There the data have level `d`, and level `301 * d` is still below `σ (s + 240)`.
  obtain ⟨τ, hτ, τ_le⟩ := hσ.exists_absorbs_id
  have size_le {r} (hr : r ≤ s + 120) : σ r ≤ τ d := (σ.mono hr).trans τ.strictMono.le_apply
  have room : τ (301 * d) ≤ σ (s + 240) := τ_le (by small)
  have G₀_level (j i) : G₀ j i ∈ X.smallFunctions τ d :=
    smallPolyRoots_mono (size_le (r := s + 110) (by omega)) le_rfl
      (by simp [G₀, Pi.single_apply, ite_mem, zero_mem_smallPolyRoots])
  have le : σ s ≤ τ d := size_le le_self_add
  have model : X.IsSmallModel τ d := hX.of_size_le (σ.mono le_self_add)
  refine span_mono ?_ <| model.mem_span_dotProduct_mem_of_mem_span hτ
    (smallPolyRoots_mono le le_rfl)
    (card.trans le) (few.trans (size_le le_rfl)) G₀_level spanned₀ (t := 301 * d) (by omega)
  exact fun ψ ⟨small, poles⟩ ↦ ⟨fun i ↦ smallPolyRoots_mono room le_rfl (small i), poles⟩

/-- **Sections of a line bundle are spanned by sections of bounded degree and height**, the case of
one entry of `mem_span_of_forall_mem_span`. Let `k` have characteristic zero and the coordinates
level `s`. At each valuation ring `O` over `k` let `f * m ∈ O` for some `m ≠ 0` of level `s` (with
an equation of degree and height bounded by `σ s`). Then `f` is a `k`-linear combination of
functions `g` of level `s + 240` such that each `O` has a twin `V`, with the same members of level
`s`, where `f * m ∈ V` implies `g * m ∈ O` for `m` of level `s`. -/
theorem mem_span_of_exists_mul_mem (bounded : ∀ O : ValuationSubring K, O.IsOver k →
      ∃ m ∈ X.smallFunctions σ s, m ≠ 0 ∧ f * m ∈ O) :
    f ∈ span k {g ∈ X.smallFunctions σ (s + 240) | ∀ O : ValuationSubring K, O.IsOver k →
      ∃ V : ValuationSubring K, V.IsOver k ∧ X.smallFunctions σ s ∩ V = X.smallFunctions σ s ∩ O ∧
        ∀ m ∈ X.smallFunctions σ s, f * m ∈ V → g * m ∈ O} := by
  -- Read `f = (f m) m⁻¹` as a vector with one entry.
  have spanned := hX.mem_span_of_forall_mem_span hσ (θ := fun _ : Unit ↦ f) (by small)
    fun O hO _ ↦ by
    obtain ⟨m, small, ne, mem⟩ := bounded O hO
    rw [← mul_inv_cancel_right₀ ne f]
    exact smul_mem _ (⟨_, mem⟩ : O) (subset_span (by small))
  -- The entries of the vectors `ψ` that span it serve as `g`.
  refine mapsTo_span (f := LinearMap.proj ()) ?_ spanned
  rintro ψ ⟨ψ_small, passes⟩
  refine ⟨ψ_small (), fun O hO ↦ ?_⟩
  obtain ⟨V, hV, twin, tests⟩ := passes O hO
  exact ⟨V, hV, twin, fun m hm ↦ by simpa [dotProduct] using tests (fun _ ↦ m) fun _ ↦ hm⟩

end IsSmallModel

end FunctionField.AffineModel

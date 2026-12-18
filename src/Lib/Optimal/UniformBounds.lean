import Lib.Optimal.PilaZannier.LargeOrbits

/-!
# Bounds for optimal subvarieties from Pink's form

This file derives bounds for the optimal subvarieties of a closed set `Y` from Pink's form of the
Zilber–Pink conjecture. Here `Y` lies in a quasi-projective variety `P` over `ℂ` with a family `G`
of special subvarieties. A subvariety of `Y` is *optimal* if all larger ones in `Y` have larger
codimension in their *special closure*, the least special subvariety containing them. Write `d` for
the dimension of the special closure of a point (`hullDim`), and `c D` for the number of independent
algebraic relations among the members of a finite set `D` (`Finset.corank`). Pink's form with
heights (`HasSmallHulls`) says that a point `p` that is algebraic over `D`, with bounded equations,
lies on a set of bounded degree and height on which `d ≤ d p + c D`. `New.Shimura` and `New.Mixed`
prove it, and use this file.

Let `V` be a component of `Y`. If the optimal subvarieties `Z ⊂ V` lie in a bounded set `X` that
does not contain `V`, replace `V` by `V ∩ X`; by induction on the dimension the optimal subvarieties
are few and bounded (`familySizeLE_isOptimal_of_hasSparseGaps`). To find `X`, note that a generic
point `p` of `Z` adds at most `dim V - dim Z` relations to the constants `T` of `V`, while
`d p + dim V - dim Z` is less than the dimension of the special closure of `V`. If `Y` has bounded
height, `T` is not needed and Pink's form gives `X` (`HasSmallHulls.hasSparseGaps`); so number,
degrees and heights of the optimal `Z` are bounded (`hasEquationsOfSize_of_isOptimal`). Otherwise
pass to `V ^ k` with `k > #T`, where the difference is at least `k`, and use Pink's form on `P ^ k`.
This file proves one step of squaring (`IsSquare.hasSparseGaps`). Its users iterate the step, and so
bound number and degrees in terms of the size of `P` and the degree of `Y` alone.

Reference: Scanlon, Automatic uniformity, 2004, Thm 2.4 (special points); Stoll, Uniform bounds for
the number of rational points on hyperelliptic curves of small Mordell-Weil rank, 2019, §2, Thm 2.4
(Pink's conjecture on fibre powers, after Caporaso, Harris, Mazur 1997).
-/

open Growth Set Size

local notation "ℚ̄" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)

namespace QuasiProjectiveModel

variable {A C : Type} {P : QuasiProjectiveModel A} {R : QuasiProjectiveModel C}
  {σ ρ : GrowthScale} {s g δ : ℕ} {V Y : Set A} {𝒦 : Set ℂ}

/-- With all numbers as constants, the size of equations bounds only their degree. -/
theorem hasEquationsOfSize_univ_iff : P.HasEquationsOfSize (σ s) V univ ↔
    P.IsCutOut univ (σ s) V := by
  rw [HasEquationsOfSize, univ_subset_iff.1 fun _ => mem_smallPolyRoots_of_mem]

namespace SpecialStructure

variable (G : P.SpecialStructure) (K : R.SpecialStructure)

/-- The Zilber–Pink conjecture in Pink's form, for points and with a bound on heights. Write `d q`
for the dimension of the special closure (*hull*) of a point `q`. Let the ratios of the coordinates
of `p` be algebraic over a finite set `D`, by integer equations of degree at most `g` and `ℓ¹`-norm
at most `2 ^ g`, where `g ≥ g₀`. Then `p` lies on a set `T` on which `d` exceeds `d p` by at most
the number of independent relations in `D`, and whose equations have degree and height at most
`ack 10 (10 ^ 19 * (g + 1))`. This crude bound is wide enough for pure and mixed Shimura
varieties. -/
def HasSmallHulls (g₀ : ℕ) : Prop :=
  ∀ g ≥ g₀, ∀ ⦃p⦄ ⦃D : Finset ℂ⦄, p ∈ P.carrier → HasRatiosIn (smallPolyRoots g D) (P.coords p) →
    ∃ T, P.HasEquationsOfSize (ack 10 (10 ^ 19 * (g + 1))) T ∧ p ∈ T ∧
      ∀ q ∈ T, G.hullDim q ≤ G.hullDim p + D.corank

/-- The variety `R` with special subvarieties `K` plays the part of `P × P`. A map `t` sends pairs
of points of `P` to `R`, locally the coordinates of `R` are products of coordinates of `P` (Segre),
and special closures project to both factors with the expected fibre dimensions. Besides `P × P`
itself, `R` may be the square of a variety with a special subvariety of which `P` is a finite
cover. -/
structure IsSquare (t : A → A → C) : Prop where
  /-- Every pair of points is a point of the square. -/
  pair_mem : ∀ {p q}, p ∈ P.carrier → q ∈ P.carrier → t p q ∈ R.carrier
  /-- Near each pair the coordinates are products of coordinates of the members. -/
  segre : RefinesCoords (P.carrier ×ˢ P.carrier)
    (fun x => segreProduct (P.coords x.1) (P.coords x.2)) fun x => R.coords (t x.1 x.2)
  /-- Write `d` for the dimension of the special closure of a point. If `(p, q)` lies in the special
  closure of `(x, y)`, then `d (p, q) - d p ≤ d (x, y) - d x`, and likewise for the second members.
  In examples these differences are the dimensions of the fibres of the special closures. -/
  dim_hull_le : ∀ {p q x y}, p ∈ P.carrier → q ∈ P.carrier → x ∈ P.carrier → y ∈ P.carrier →
    t p q ∈ K.hull (t x y) →
    K.hullDim (t p q) + G.hullDim x ≤ K.hullDim (t x y) + G.hullDim p ∧
    K.hullDim (t p q) + G.hullDim y ≤ K.hullDim (t x y) + G.hullDim q

/-- The point `p` of `V` has *gap* `j`, with new parameters that enlarge a finite set `E` of numbers
to `E'`, if the dimension of the special closure of `V` exceeds that of the special closure (*hull*)
of `p` by at least `j` plus the number of new relations. Generic points of optimal subvarieties
other than `V` have gap one (`exists_hasGap_one`), and gaps add up in products. -/
structure HasGap (j g : ℕ) (E E' : Finset ℂ) (V : Set A) (p : A) : Prop where
  mem : p ∈ V
  subset : E ⊆ E'
  /-- The ratios of the coordinates are polynomials of size `j` in roots of size `g` over `E'`, such
  as products of `j` of them. -/
  root : HasRatiosIn (smallPolyValues j (smallPolyRoots g E')) (P.coords p)
  /-- A special set that contains `V` is larger than the hull of `p` by at least `j` plus the number
  `corank E' - corank E` of new relations. -/
  le_dim : ∀ {S}, G.Special S → V ⊆ S → G.hullDim p + E'.corank + j ≤ P.dim S + E.corank

/-- The points of gap `j` (`HasGap`) are *sparse*, from the bound `g` on. Let the growth scale `σ`
absorb `ack 10`, the bound in `HasSmallHulls`, and let `g ≤ σ s`. Then each subvariety `V` has a
finite set of numbers `E ⊇ T` and a set `X` with `V ⊄ X` that holds all points of `V` of gap `j`
from `E`, with roots of size `σ s`. The equations of `X` have size `σ (s + 120)` over the constants
`𝒦` (`HasEquationsOfSize`); the `120` is a crude count of levels lost. -/
def HasSparseGaps (𝒦 : Set ℂ) (j : ℕ) (T : Finset ℂ) (g : ℕ) : Prop :=
  ∀ ⦃σ : GrowthScale⦄ ⦃s⦄, σ.Absorbs (ack 10) → g ≤ σ s → ∀ ⦃V⦄, P.IsSubvariety V →
    ∃ E ⊇ T, ∃ X, P.HasEquationsOfSize (σ (s + 120)) X 𝒦 ∧ ¬V ⊆ X ∧
      ∀ p E', G.HasGap j (σ s) E E' V p → p ∈ X

variable {G} {T E E' E'' : Finset ℂ} {j : ℕ} {p q : A}

section Parameters

variable (hσ : σ.Absorbs id) (defined : G.IsDefinedOver ℚ̄) (card_le : Fintype.card P.κ ≤ σ s)
  {D : Finset ℂ} (hp : p ∈ P.carrier) (root : HasRatiosIn (smallPolyRoots (σ s) D) (P.coords p))
include hσ defined card_le hp root

/-- **A point with few relations lies on a small set with few parameters.** Let the special
subvarieties be defined over `ℚ̄`, let `σ` absorb `id`, and let `σ s` bound the number of
coordinates. Let the ratios of
the coordinates of `p` be roots of size `σ s` over a finite set `D` (`smallPolyRoots`). Then `p` is
a generic point over `ℚ̄` of a subvariety `Z` of a set `Y` with equations of size `σ (s + 40)`, and
the entries of each vector over `Y` are roots of size `σ (s + 20)` over `corank D + dim Z + 1`
numbers. -/
theorem exists_isGenericPoint_parameters_card_le :
    ∃ Y, ∃ Z ⊆ Y, ∃ x, P.HasEquationsOfSize (σ (s + 40)) Y ∧ P.IsGenericPoint ℚ̄ Z p x ∧
      ∀ y ∈ P.cone Y, HasParametersLE (D.corank + P.dim Z + 1) (σ (s + 20)) ∅ y := by
  -- Take a general vector `x` on the line of `p`, with entries small over `D'`, and its locus `Z`.
  obtain ⟨_, x, D', line, relations : D'.corank ≤ D.corank, entries⟩ :=
    exists_isGenericPoint_corank_le hp root
  obtain ⟨Z, _, locus, cut⟩ := defined.exists_locus line
  -- Let `Y` be the zero set of the small integer equations `𝒢` of `x`. They hold on `Z`.
  let 𝒢 := {F ∈ smallPolysOver (σ (s + 20)) ∅ P.κ | F.eval x = 0}
  have small (F) (hF : F ∈ 𝒢) : F.AlgebraicSizeLE (σ (s + 40)) :=
    algebraicSizeLE_of_mem_smallPolysOver hσ (smallPolysOver_mono le_rfl (empty_subset _) hF.1)
  have in_Y : Z ⊆ P.zeroSet 𝒢 := locus.subset_zeroSet
    fun F hF => ⟨(small F hF).2.trans smallPolyRoots_subset_algebraicClosure, hF.2⟩
  -- The vector `x` has transcendence degree at most `dim Z + 1`. So by Perron's theorem any
  -- `d > corank D + dim Z + 1` entries `J` have a small relation `Δ`. It holds at each `y` over
  -- `Y`.
  have degree : pointDim ℚ̄ x ≤ P.dim Z + 1 :=
    defined.pointDim_le cut locus.isSubvariety ⟨p, locus.mem, locus.above⟩
  have related {y} (hy : y ∈ P.cone (P.zeroSet 𝒢)) (d) (many : d > D.corank + P.dim Z + 1)
      (J : Fin d ↪ P.κ) : HasSmallRelation (σ (s + 20)) ∅ (y ∘ J) := by
    have d_le : d ≤ Fintype.card P.κ := by simpa using Fintype.card_le_of_embedding J
    replace many : D'.corank + pointDim ℚ̄ x < d := by omega
    obtain ⟨Δ, hΔ, ne, zero⟩ : HasSmallRelation (σ (s + 20)) ∅ (x ∘ J) :=
      D'.hasSmallRelation_of_corank_add_pointDim_lt entries many (by small) J
    have equation : Δ.rename J ∈ 𝒢 := ⟨rename_mem_smallPolysOver hΔ J, by rwa [Δ.eval_rename]⟩
    exact ⟨Δ, hΔ, ne, (Δ.eval_rename ..).symm.trans (mem_ideal_zeroSet equation y hy)⟩
  exact ⟨P.zeroSet 𝒢, Z, in_Y, x, ⟨𝒢, small, rfl⟩, locus,
    fun y hy => hasParametersLE_of_hasSmallRelation (related hy)⟩

/-- **A point may be replaced by a generic point of an optimal subvariety.** Under the same
hypotheses, `p` lies in the special closure (hull) of a generic point `q` of an optimal subvariety
`W` of a set `Y` with equations of size `σ (s + 40)`. The entries of the vector of `q` are roots of
size `σ (s + 20)` over a finite set `E`, and `d q + corank E ≤ d p + corank D` for the dimension `d`
of the hull. This is the first step towards Pink's form of the conjecture (`HasSmallHulls`). -/
theorem exists_isOptimal_of_mem_smallPolyRoots :
    ∃ Y W q y, P.HasEquationsOfSize (σ (s + 40)) Y ∧ P.IsOptimal G.Special Y W ∧
      P.IsGenericPoint ℚ̄ W q y ∧ p ∈ G.hull q ∧ ∃ E : Finset ℂ,
        (∀ i, y i ∈ smallPolyRoots (σ (s + 20)) E) ∧
          G.hullDim q + E.corank ≤ G.hullDim p + D.corank := by
  -- Enlarge `Z` to an optimal subvariety `W` of `Y`, with a generic point `q`.
  obtain ⟨Y, Z, in_Y, x, small, locus, parameters⟩ :=
    exists_isGenericPoint_parameters_card_le hσ defined card_le hp root
  obtain ⟨W, optimal, larger : Z ⊆ W, defect_le⟩ :=
    locus.isSubvariety.exists_isOptimal (Special := G.Special) P.isNoetherian in_Y
  obtain ⟨q, y, generic⟩ := IsSubvariety.exists_isGenericPoint optimal.isSubvariety ℚ̄
  -- The defect does not grow, and the hulls of `q` and `p` are the special closures.
  replace defect_le : (G.hullDim q - P.dim W : ℤ) ≤ G.hullDim p - P.dim Z := by
    rwa [(defined.isSpecialClosure_hull generic).defect_eq P.isNoetherian,
      (defined.isSpecialClosure_hull locus).defect_eq P.isNoetherian] at defect_le
  -- The vector `y` of `q` has few parameters `E`, and more than `dim W` independent entries.
  obtain ⟨E, few, root'⟩ := parameters y ⟨q, optimal.subset generic.mem, generic.above⟩
  replace root' (i) : y i ∈ smallPolyRoots (σ (s + 20)) E := by simpa using root' i
  have relations := calc E.corank + P.dim W
    _ < E.corank + pointDim ℚ̄ y := add_lt_add_right generic.dim_lt_pointDim _
    _ ≤ E.card := Finset.corank_add_pointDim_le root'
    _ ≤ D.corank + P.dim Z + 1 := few
  exact ⟨Y, W, q, y, small, optimal, generic, defined.subset_hull generic (larger locus.mem), E,
    root', by linarith [defect_le, relations]⟩

end Parameters

/-! ### Squares -/

namespace IsSquare

variable {K} {t : A → A → C} (square : G.IsSquare K t) {X : Set C}
include square

/-- If `(p, q) ↦ t p q` makes `R` a square of `P`, so does `(q, p) ↦ t p q`. -/
theorem symm : G.IsSquare K fun q p => t p q where
  pair_mem hq hp := square.pair_mem hp hq
  segre x hx := by
    -- Exchange the two indices in the choice `c` of products.
    obtain ⟨c, ne, multiple⟩ := square.segre x.swap hx.symm
    refine ⟨.swap ∘ c, ?_⟩
    simpa only [← Function.comp_assoc, segreProduct_comp_swap] using
      ⟨ne, fun y hy => multiple y.swap hy.symm⟩
  dim_hull_le hq hp hy hx mem := (square.dim_hull_le hp hq hx hy mem).symm

/-- **Rows keep the degree.** If `X` is cut out in degree `δ`, so is the set of the `q` with
`(p, q) ∈ X`. -/
theorem isCutOut_row (hp : p ∈ P.carrier) (hX : R.IsCutOut univ δ X) :
    P.IsCutOut univ δ (P.carrier ∩ t p ⁻¹' X) := by
  -- The products of coordinates of `p` and `q` are linear forms `ℓ` in those of `q`.
  let ℓ : (P.κ → ℂ) →ₗ[ℂ] _ := .pi fun i : P.κ × P.κ => P.coords p i.1 • .proj i.2
  have refines : RefinesCoords P.carrier (ℓ ∘ P.coords) (R.coords ∘ t p) :=
    square.segre.comp (f := (p, ·)) fun _ => mk_mem_prod hp
  exact hX.preimage ℓ (fun _ => square.pair_mem hp) refines

theorem isClosed_row (hp : p ∈ P.carrier) (hX : R.IsClosed X) :
    P.IsClosed (P.carrier ∩ t p ⁻¹' X) :=
  have ⟨_, cut⟩ := hX.exists_isCutOut
  (square.isCutOut_row hp cut).isClosed

variable (hV : P.IsSubvariety V)
include hV

/-- **The square of a subvariety is irreducible.** -/
theorem subset_or_subset (X X') (hX : R.IsClosed X) (hX' : R.IsClosed X')
    (cover : image2 t V V ⊆ X ∪ X') : image2 t V V ⊆ X ∨ image2 t V V ⊆ X' := by
  -- Let `X` miss `(a, b)` and `X'` miss `(a', b')`. Each row `{p} × V` lies in `X` or in `X'`.
  have subset := hV.isClosed.subset
  simp only [image2_subset_iff] at cover ⊢
  by_contra! ⟨⟨a, ha, b, hb, off⟩, a', ha', b', hb', off'⟩
  have row (p) (hp : p ∈ V) : V ⊆ P.carrier ∩ t p ⁻¹' X ∨ V ⊆ P.carrier ∩ t p ⁻¹' X' :=
    hV.subset_or_subset _ _ (square.isClosed_row (subset hp) hX)
      (square.isClosed_row (subset hp) hX') (by grind)
  -- So the columns of `X` at `b` and of `X'` at `b'` cover `V`, and one of them contains it.
  obtain le | le : V ⊆ P.carrier ∩ (t · b) ⁻¹' X ∨ V ⊆ P.carrier ∩ (t · b') ⁻¹' X' :=
    hV.subset_or_subset _ _ (square.symm.isClosed_row (subset hb) hX)
      (square.symm.isClosed_row (subset hb') hX') (by grind)
  · exact off (le ha).2
  · exact off' (le ha').2

/-- **A gap shows in each row** `{p} × V`. Write `(p, q)` for `t p q`, and `d` for the dimension of
the special closure (hull) of a point. Let `q` have gap `j` in the subvariety `V`, with parameters
that enlarge `E` to `E'` (`HasGap`). Then `d (p, y) - d (p, q) ≥ j + corank E' - corank E` for some
`y` in `V`. -/
theorem exists_le_hullDim_row (hp : p ∈ P.carrier) (gap : G.HasGap j g E E' V q) :
    ∃ y ∈ V, K.hullDim (t p q) + E'.corank + j ≤ K.hullDim (t p y) + E.corank := by
  -- Take `y` general for the special sets and their rows. Its hull contains `V`.
  obtain ⟨y, _, generic, ⟨⟨special, in_hull⟩, -⟩, general⟩ :=
    G.exists_isGenericPoint_isSpecialClosure hV ℚ̄ (K.countable_special.image _)
      (forall_mem_image.2 fun _ hS => square.isClosed_row hp (K.isClosed_of_special hS))
  have larger : G.hullDim q + E'.corank + j ≤ G.hullDim y + E.corank := gap.le_dim special in_hull
  -- Project the hull of `(p, y)`, which contains the row, to the second factor.
  have hy := generic.mem_carrier
  have mem := square.pair_mem hp hy
  have row : V ⊆ P.carrier ∩ t p ⁻¹' K.hull (t p y) :=
    general _ ⟨_, K.special_hull mem, rfl⟩ ⟨hy, K.mem_hull mem⟩
  obtain ⟨hq, inside⟩ := row gap.mem
  exact ⟨y, generic.mem, by linarith [(square.dim_hull_le hp hq hp hy inside).2]⟩

/-- **Gaps add up.** Let `p` and `q` have gap `j` in `V` (`HasGap`), with parameters that enlarge
`E` to `E'` and then `E'` to `E''`. Then the pair has gap `2 j` in each set `X` that contains
`V × V`. -/
theorem hasGap_pair (pairs : image2 t V V ⊆ X) (gap : G.HasGap j g E E' V p)
    (gap' : G.HasGap j g E' E'' V q) : K.HasGap (2 * j) g E E'' X (t p q) := by
  have subset := hV.isClosed.subset
  refine ⟨pairs (mem_image2_of_mem gap.mem gap'.mem), gap.subset.trans gap'.subset, ?_,
    fun special inside => ?_⟩
  · -- The coordinates of the pair are proportional to products of coordinates of `p` and `q`, so
    -- their ratios are products of ratios.
    have mem := mk_mem_prod (subset gap.mem) (subset gap'.mem)
    obtain ⟨c, ne, segre⟩ := square.segre _ mem
    have products : HasRatiosIn (smallPolyValues (j + j) (smallPolyRoots g E''))
        (segreProduct (P.coords p) (P.coords q)) := fun i l => by
      simpa only [segreProduct, mul_div_mul_comm] using mul_mem_smallPolyValues_add
        (smallPolyValues_mono le_rfl (smallPolyRoots_mono le_rfl gap'.subset) (gap.root ..))
          (gap'.root ..)
    rw [two_mul]
    exact products.of_proportional (.of_mem_span (segre _ mem) ne)
  -- Replace `q` by a general point `y` of `V`, then `p` by a general point `x`. Each step raises
  -- the dimension of the hull by `j` and the new relations.
  obtain ⟨y, hy, in_row⟩ := square.exists_le_hullDim_row hV (subset gap.mem) gap'
  obtain ⟨x, hx, in_column⟩ := square.symm.exists_le_hullDim_row hV (subset hy) gap
  linarith [in_row, in_column, K.hullDim_le special (inside (pairs (mem_image2_of_mem hx hy)))]

omit hV in
/-- **Sparseness descends from the square.** If only degrees count, the points of gap `j` are sparse
as soon as those of gap `2 j` are so in the square. -/
theorem hasSparseGaps (sparse : K.HasSparseGaps univ (2 * j) T g) : G.HasSparseGaps univ j T g := by
  -- The closure `W` of `V × V` is a subvariety.
  intro σ s hσ hg V hV
  have subset := hV.isClosed.subset
  obtain ⟨W, -, hW, pairs : image2 t V V ⊆ W, least⟩ :=
    R.isNoetherian.exists_isSubvariety_of_prime _ (hV.nonempty.image2 hV.nonempty).not_subset_empty
      (square.subset_or_subset hV) R.isNoetherian.univ
      (image2_subset_iff.2 fun _ hp _ hq => square.pair_mem (subset hp) (subset hq))
  -- Let `X ⊉ W` hold the points of gap `2 j` in `W`. It misses a pair `(a, b)`.
  obtain ⟨E, hE, X, cut, proper, holds⟩ := sparse hσ hg hW
  replace proper : ¬image2 t V V ⊆ X :=
    fun le => proper (least X cut.isClosed (subset_inter pairs le))
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, off : t a b ∉ X⟩ := not_subset.1 proper
  simp only [hasEquationsOfSize_univ_iff] at cut ⊢
  -- The column of `X` at `b` will do, unless it misses a point `p` of gap `j`.
  by_cases! column : ∀ p E', G.HasGap j (σ s) E E' V p → t p b ∈ X
  · exact ⟨E, hE, _, square.symm.isCutOut_row (subset hb) cut, fun le => off (le ha).2,
      fun p E' gap => ⟨subset gap.mem, column p E' gap⟩⟩
  -- Then the row of `X` at `p` will do, over the parameters of `p`, as gaps add up.
  obtain ⟨p, E', gap, off : t p b ∉ X⟩ := column
  have row (q E'') (gap' : G.HasGap j (σ s) E' E'' V q) : t p q ∈ X :=
    holds _ E'' (square.hasGap_pair hV pairs gap gap')
  exact ⟨E', hE.trans gap.subset, _, square.isCutOut_row (subset gap.mem) cut,
    fun le => off (le hb).2, fun q E'' gap' => ⟨subset gap'.mem, row q E'' gap'⟩⟩

end IsSquare

/-! ### Points with a large gap are sparse -/

/-- Assume Pink's form of the Zilber–Pink conjecture (`HasSmallHulls`), and let `j` exceed the
number of the constants `T`. Then the points of gap `j` (`HasGap`) in a subvariety `V` lie in a set
with small equations that does not contain `V` (`HasSparseGaps`). Here `g` bounds `j` and the number
of coordinates. -/
theorem HasSmallHulls.hasSparseGaps (pink : G.HasSmallHulls g) (card : Fintype.card P.κ ≤ g)
    (hj : j ≤ g) (lt : T.card < j) : G.HasSparseGaps 𝒦 j T g := by
  -- Let the hull of the point `q` of `V` contain `V`. The small sets that miss `q` are few, so
  -- their union `X` is small. It misses `q`; we show that it holds the points of gap `j` over `T`.
  intro σ s hσ hg V hV
  obtain ⟨q, hq, ⟨special, in_hull⟩, -⟩ := G.exists_isSpecialClosure_hull hV
  replace card := card.trans hg
  let 𝒲 := {W | P.HasEquationsOfSize (σ (s + 80)) W ∧ q ∉ W}
  have family : P.FamilySizeLE (σ (s + 97)) 𝒲 :=
    (familySizeLE_setOf_hasEquationsOfSize hσ.id_of_ack (by small)).mono (fun _ => And.left) le_rfl
  let X := ⋃₀ 𝒲
  have cut : P.HasEquationsOfSize (σ (s + 120)) X := family.sUnion hσ.id_of_ack (by small)
  have misses : q ∉ X := by simp [X, 𝒲]
  suffices holds : ∀ p E, G.HasGap j (σ s) T E V p → p ∈ X from
    ⟨T, le_rfl, X, cut.of_le le_rfl (empty_subset _), (misses <| · hq), holds⟩
  -- For a point `p` with this gap, `d p + corank E < d q`. So the set `W` of Pink's form misses
  -- `q`.
  intro p E gap
  have larger : G.hullDim p + E.corank + j ≤ G.hullDim q + T.corank := gap.le_dim special in_hull
  have large : G.hullDim p + E.corank < G.hullDim q := by
    linarith [larger, lt, T.corank_add_pointDim]
  have root : HasRatiosIn (smallPolyRoots (σ (s + 20)) E) (P.coords p) := gap.root.mono <|
    (smallPolyValues_mono (hj.trans hg) le_rfl).trans
      (smallPolyValues_subset_smallPolyRoots hσ.id_of_ack le_rfl)
  obtain ⟨W, small, mem, dim_le⟩ :=
    pink (σ (s + 20)) (by small) (hV.isClosed.subset gap.mem) root
  have off : q ∉ W := fun on_W => (dim_le q on_W).not_gt large
  have size_le : ack 10 (10 ^ 19 * (σ (s + 20) + 1)) ≤ σ (s + 80) := hσ.iterate_le (by small) 1
  exact ⟨W, ⟨small.of_le size_le, off⟩, mem⟩

/-! ### Induction on the dimension

Equations have *size* `g` over a set of numbers if their degrees are at most `g` and their
coefficients are algebraic over the set, by integer equations of degree and logarithmic height at
most `g` (`HasEquationsOfSize`). The numbers come from a set `𝒦`, which is empty if heights are to
be bounded, and `ℂ` if only degrees are. -/

/-- **Optimal subvarieties give points of gap one.** Let the entries of each vector over the
subvariety `V` be roots of size `σ s` over numbers `T ⊆ E` and `dim V + 1` parameters. Let `Z ≠ V`
be optimal in `V`. For each closed set `X` there is a point `p`, algebraic over a slightly larger
set `E'`, that lies in `X` only if `Z` does, and such that the special closure of `V` exceeds that
of `p` in dimension by more than the number of new relations in `E'` (`HasGap`, with the bound
`σ (s + 10)`). -/
theorem exists_hasGap_one (hV : P.IsSubvariety V)
    (parameters : ∀ x ∈ P.cone V, HasParametersLE (P.dim V + 1) (σ s) T x)
    (hE : T ⊆ E) {Z X} (hZ : P.IsOptimal G.Special V Z) (ne : Z ≠ V) (hX : P.IsClosed X) :
    ∃ p E', G.HasGap 1 (σ (s + 10)) E E' V p ∧ (p ∈ X → Z ⊆ X) := by
  -- Take a generic point `p` of `Z` over the field of the numbers in `E`.
  classical
  obtain ⟨p, x, generic, closure, in_X⟩ := G.exists_isGenericPoint_isSpecialClosure hZ.isSubvariety
    E.adjoinField.toSubfield (countable_singleton X) (by simpa)
  -- Its vector `x` needs at most `dim V + 1` parameters `D`, which add at most `dim V - dim Z`
  -- relations.
  obtain ⟨D, few, root⟩ := parameters x ⟨p, hZ.subset generic.mem, generic.above⟩
  replace root (i) : x i ∈ smallPolyRoots (σ s) (E ∪ D :) :=
    smallPolyRoots_mono le_rfl (by grind) (root i)
  have relations : (E ∪ D).corank + P.dim Z ≤ E.corank + P.dim V := by
    linarith [generic.corank_add_dim_lt root, few]
  have ratio : HasRatiosIn (smallPolyRoots (σ (s + 10)) (E ∪ D :)) (P.coords p) :=
    fun i j => generic.above.div_eq i j ▸ div_mem_smallPolyRoots (root i) (root j)
  refine ⟨p, E ∪ D, ⟨hZ.subset generic.mem, Finset.subset_union_left,
    ratio.mono fun _ => mem_smallPolyValues_self le_rfl, fun {S} special inside => ?_⟩, in_X X rfl⟩
  -- As `Z` is optimal, its codimension in the hull of `p` is less than that of `V` in a special
  -- `S`.
  have codim : G.hullDim p + P.dim V < P.dim S + P.dim Z := by
    linarith [closure.defect_eq P.isNoetherian,
      hZ.defect_lt_codim hV (hZ.subset.ssubset_of_ne ne) special (subset_inter le_rfl inside)]
  omega

section Cut

-- The model has size `g`. By `sparse` the points of gap one are sparse over any constants `T`, from
-- a bound on that leaves room for squaring the model `#T` times.
variable (hρ : ρ.Absorbs (ack 10)) (size : P.SizeLE g 𝒦)
  (sparse : ∀ T : Finset ℂ, ↑T ⊆ 𝒦 → G.HasSparseGaps 𝒦 1 T (ack 10 (g + 100 * T.card)))
include hρ size sparse

/-- **Cutting a subvariety down.** Let the model have size `g` over `𝒦`, and let the points of gap
one be sparse (`sparse`); this is the input of Zilber–Pink type. Let `ρ` absorb `ack 10`, and let
`ρ s ≥ g` bound the equations of the subvariety `V` over `𝒦`. Then the optimal subvarieties of `V`
other than `V` lie in a proper subset whose equations are bounded by `ρ (s + 200)`. -/
theorem exists_ssubset_isCutOut (le : g ≤ ρ s) (hV : P.IsSubvariety V)
    (small : P.HasEquationsOfSize (ρ s) V 𝒦) : ∃ X ⊂ V, P.HasEquationsOfSize (ρ (s + 200)) X 𝒦 ∧
      ∀ Z ≠ V, P.IsOptimal G.Special V Z → Z ⊆ X := by
  -- The points of `V` are small over few constants `T` and their parameters.
  replace size := size.mono le
  obtain ⟨T, hT, few, parameters⟩ := small.exists_parameters_card_le_dim size hρ.id_of_ack hV
  have room : ack 10 (g + 100 * T.card) ≤ ρ (s + 70) := hρ.iterate_le (by small) 1
  -- For some `E ⊇ T` a small set `X ⊉ V` holds all points of gap one, so all these subvarieties.
  obtain ⟨E, hE, X, hX, proper, holds⟩ := sparse T hT hρ room hV
  have inside (Z) (ne : Z ≠ V) (hZ : P.IsOptimal G.Special V Z) : Z ⊆ X := by
    obtain ⟨p, E', gap, general⟩ := exists_hasGap_one hV parameters hE hZ ne hX.isClosed
    exact general (holds p E' gap)
  have cut : P.HasEquationsOfSize (ρ (s + 200)) (V ∩ X) 𝒦 :=
    (small.of_le (by small)).inter (hX.of_le (by small))
  exact ⟨V ∩ X, inter_ssubset_left_iff.2 proper, cut,
    fun Z ne hZ => subset_inter hZ.subset (inside Z ne hZ)⟩

/-- **Optimal subvarieties are few and small, by induction on the dimension.** Let `g` bound the
number of coordinates of `P` and the degree and height of its equations over a set `𝒦` of numbers,
and let `ρ s ≥ g` bound those of `Y`. Let the points of gap one (`HasGap`), among them the generic
points of proper optimal subvarieties, be sparse (`sparse`). If all subvarieties of `Y` have
dimension less than `n` and `ρ` absorbs `ack 10`, the later term `ρ (s + 500 * n)` of the sequence
`ρ` bounds the number of optimal subvarieties and their equations. -/
theorem familySizeLE_isOptimal_of_dim_lt (le : g ≤ ρ s) (hY : P.HasEquationsOfSize (ρ s) Y 𝒦) {n}
    (dim_lt : ∀ Z ⊆ Y, P.IsSubvariety Z → P.dim Z < n) :
    P.FamilySizeLE (ρ (s + 500 * n)) {Z | P.IsOptimal G.Special Y Z} 𝒦 := by
  induction n generalizing s Y with
  | zero =>
    have none (Z) : ¬ P.IsOptimal G.Special Y Z :=
      fun hZ => (dim_lt Z hZ.subset hZ.isSubvariety).not_ge zero_le
    constructor <;> simp [none]
  | succ n ih => ?_
  -- The components `V` of `Y` are few and small. Cut each down to a set `X V ⊂ V`. An optimal
  -- subvariety is some `V`, or optimal in some `X V`.
  let 𝒱 := {V | P.IsComponent V Y}
  have components : P.FamilySizeLE (ρ (s + 229)) 𝒱 𝒦 :=
    hY.familySizeLE_isComponent (size.mono le) hρ.id_of_ack
  choose! X smaller cut_X inside using fun V (hV : V ∈ 𝒱) =>
    exists_ssubset_isCutOut hρ size sparse (by small) hV.isSubvariety (components.small V hV)
  have cover (Z) (hZ : P.IsOptimal G.Special Y Z) :
      ∃ V ∈ 𝒱, Z = V ∨ P.IsOptimal G.Special (X V) Z := by
    obtain ⟨V, hV, subset⟩ := P.isNoetherian.exists_isComponent hZ.isSubvariety hZ.subset
    replace hZ := hZ.of_subset subset hV.subset
    exact ⟨V, hV, (em _).imp_right fun ne => hZ.of_subset (inside V hV Z ne hZ)
      (smaller V hV).subset⟩
  -- The induction hypothesis bounds the optimal subvarieties of each `X V`, at the level `t`.
  have drop (V) (hV : V ∈ 𝒱) (Z) (subset : Z ⊆ X V) (hZ : P.IsSubvariety Z) := calc P.dim Z
    _ < P.dim V :=
      P.isNoetherian.dim_lt_dim hZ hV.isSubvariety (subset.trans_ssubset (smaller V hV))
    _ ≤ n := Nat.le_of_lt_succ (dim_lt V hV.subset hV.isSubvariety)
  set t := s + 229 + 200 + 500 * n
  have bound (V) (hV : V ∈ 𝒱) : P.FamilySizeLE (ρ t) {Z | P.IsOptimal G.Special (X V) Z} 𝒦 :=
    ih (by small) (cut_X V hV) (drop V hV)
  rw [show s + 500 * (n + 1) = t + 71 by omega]
  refine ⟨?_, fun Z hZ => ?_⟩
  · calc _ ≤ (⋃ V ∈ 𝒱, insert V {Z | P.IsOptimal G.Special (X V) Z}).encard :=
          encard_le_encard fun Z hZ => by simpa using cover Z hZ
      _ ≤ ρ (t + 71) := by
          refine ρ.encard_biUnion_le components.encard_le (fun V hV => ?_) (by omega)
          grw [encard_insert_le, (bound V hV).encard_le]
          exact_mod_cast by small
  · obtain ⟨V, hV, rfl | in_X⟩ := cover Z hZ
    · exact (components.small Z hV).of_le (by small)
    · exact ((bound V hV).small Z in_X).of_le (by small)

end Cut

/-- **Effective Zilber–Pink from sparse gaps.** Let `σ s` bound the number of coordinates, and the
equations of the model and of `Y` over `𝒦`. Let the points of gap one be sparse, and let each step
of `σ` outgrow the Ackermann function `ack 11`. Then `σ (s + 21)` bounds the number of the optimal
subvarieties of `Y`, and their equations over `𝒦`. -/
theorem familySizeLE_isOptimal_of_hasSparseGaps (hσ : σ.Absorbs (ack 11))
    (size : P.SizeLE (σ s) 𝒦)
    (sparse : ∀ T : Finset ℂ, ↑T ⊆ 𝒦 → G.HasSparseGaps 𝒦 1 T (ack 10 (σ s + 100 * T.card)))
    (hY : P.HasEquationsOfSize (σ s) Y 𝒦) :
    P.FamilySizeLE (σ (s + 21)) {Z | P.IsOptimal G.Special Y Z} 𝒦 := by
  -- Cut in a slower sequence `ρ`. All its steps fit into a few of `σ`.
  obtain ⟨ρ, hρ : ρ.Absorbs (ack 10), jump : σ.Absorbs ρ⟩ :=
    hσ.exists_absorbed_growthScale_of_ack_succ (by norm_num)
  have first : σ s ≤ ρ (σ s) := ρ.strictMono.le_apply
  have last : ρ (σ s + 500 * Fintype.card P.κ) ≤ σ (s + 21) :=
    jump.iterate_le (by small [size.card_le]) 1
  exact (familySizeLE_isOptimal_of_dim_lt hρ size sparse first (hY.of_le first)
    fun _ _ => IsSubvariety.dim_lt_card).mono le_rfl last

/-- **Zilber–Pink with heights.** Let `σ s` bound the number of coordinates and the degrees and
heights of the equations of the model and of `Y`. Let Pink's form hold from this size on, and let
each step of `σ` outgrow the Ackermann function `ack 11`. Then `σ (s + 21)` bounds the number of
the optimal subvarieties of `Y`, and the degrees and heights of their equations. -/
theorem hasEquationsOfSize_of_isOptimal (hσ : σ.Absorbs (ack 11)) (size : P.SizeLE (σ s))
    (pink : G.HasSmallHulls (σ s)) (hY : P.HasEquationsOfSize (σ s) Y) :
    P.FamilySizeLE (σ (s + 21)) {Z | P.IsOptimal G.Special Y Z} := by
  -- There are no constants, so the gap one exceeds their number. Sparseness holds from `σ s` on.
  refine familySizeLE_isOptimal_of_hasSparseGaps hσ size (fun T none ρ r hρ le => ?_) hY
  replace le : σ s ≤ ρ r := (le_self_add.trans (lt_ack_right ..).le).trans le
  exact pink.hasSparseGaps size.card_le (σ.one_le s) (by simpa using none) hρ le

end SpecialStructure

end QuasiProjectiveModel

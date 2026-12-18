import Lib.Optimal.Special

/-!
# Optimal points and their conjugates

This file contains the Galois theory in the Pila–Zannier strategy. Let `G` be a family of special
subvarieties (`SpecialStructure`) of a set `P` with homogeneous coordinates. Let `G` be defined over
a field `K ⊆ ℂ` (`IsDefinedOver`), and let the closed set `V` be cut out over `K`. The *hull* of a
point is the least special subvariety through it. A point `p ∈ V` is *optimal* if every subvariety
of `V` of positive dimension through `p` has, in any special subvariety, codimension greater than
the dimension of the hull of `p`.

Conjugation over `K` permutes the special subvarieties (`special_conjugate`). Hence the conjugates
of an optimal point are optimal, so the number of optimal points bounds their degrees over `K`
(`pointDegreeLE_of_isOptimalPoint`). Let `K` be countable, so that generic points exist. The *locus*
of a point, its Zariski closure over an algebraically closed `K`, is a subvariety (`exists_locus`).
It lies in `V` and in the hull (`exists_locus_subset`). So optimal points are algebraic, an optimal
subvariety is the locus of its generic point, and this point is optimal in the section of `V` that
fixes the ratios of a transcendence basis of coordinates (`isOptimalPoint_linearSection`). With
these facts `Lib.Optimal.PilaZannier.LargeOrbits` and `New.Mixed.Optimal` reduce bounds on optimal
subvarieties to bounds on points.

Reference: Daw, Ren, Applications of the hyperbolic Ax-Schanuel conjecture, 2018, §11; Barroero,
Dill, Distinguished categories and the Zilber-Pink conjecture, 2021, Lemmas 10.2, 10.4.
-/

open IntermediateField MvPolynomial Set

namespace QuasiProjectiveModel.SpecialStructure

variable {A : Type} {P : QuasiProjectiveModel A} {K : Subfield ℂ} {δ : ℕ} {V W S Y : Set A}
    {p p' q : A}
  {x : P.κ → ℂ} {τ : Gal(ℂ/K)} {d : ℕ}

namespace IsDefinedOver

variable {G : P.SpecialStructure} (hG : G.IsDefinedOver K)
include hG

/-! ### Hulls and conjugation -/

/-- What is defined over `K` is defined over each extension of `K`. -/
theorem extendScalars (L : IntermediateField K ℂ) : G.IsDefinedOver L.toSubfield :=
  fun τ : Gal(ℂ/L) => hG (τ.restrictScalars K)

/-- Each point has a conjugate under each automorphism of `ℂ` over `K`. -/
theorem exists_isConjugate (τ : Gal(ℂ/K)) (hp : p ∈ P.carrier) : ∃ q, P.IsConjugate τ p q :=
  (hG τ p hp).imp fun _ => And.left

/-- If two points are conjugate over `K`, the least special subvarieties through them have the same
dimension. -/
theorem dim_hull_eq_of_isConjugate (h : P.IsConjugate τ p p') : G.hullDim p' = G.hullDim p := by
  have le {τ : Gal(ℂ/K)} {p p'} (h : P.IsConjugate τ p p') : G.hullDim p' ≤ G.hullDim p := by
    obtain ⟨q, hq, dim_le⟩ := hG τ p h.left_mem
    rwa [hullDim, G.hull_eq_of_proportional h.right_mem hq.right_mem (h.proportional hq)]
  exact (le h).antisymm (le (τ := τ.symm) h.symm)

/-- The conjugate over `K` of a subvariety is a subvariety of the same dimension. -/
theorem isSubvariety_conjugate (τ : Gal(ℂ/K)) (hW : P.IsSubvariety W) :
    P.IsSubvariety (P.conjugate τ W) ∧ P.dim (P.conjugate τ W) = P.dim W :=
  hW.conjugate (fun _ => hG.exists_isConjugate τ) fun _ => hG.exists_isConjugate τ.symm

/-- **Conjugates over `K` of special subvarieties are special**, and have the same dimension. -/
theorem special_conjugate (τ : Gal(ℂ/K)) (hS : G.Special S) :
    G.Special (P.conjugate τ S) ∧ P.dim (P.conjugate τ S) = P.dim S := by
  -- The conjugate lies in the hull of one of its points `z'`, and this hull is no larger.
  obtain ⟨subvariety, dim_eq⟩ := hG.isSubvariety_conjugate τ (G.isSubvariety S hS)
  obtain ⟨z', ⟨z, hz, conjugate⟩, ⟨special, subset⟩, -⟩ := G.exists_isSpecialClosure_hull subvariety
  have dim_le := calc G.hullDim z'
    _ = G.hullDim z := hG.dim_hull_eq_of_isConjugate conjugate
    _ ≤ P.dim S := G.hullDim_le hS hz
    _ = P.dim (P.conjugate τ S) := dim_eq.symm
  exact ⟨by rwa [P.isNoetherian.eq_of_dim_le subvariety (G.isSubvariety _ special) subset dim_le],
    dim_eq⟩

/-- **Conjugation keeps hulls.** If an automorphism of `ℂ` over `K` carries `p` to `p'`, it carries
the hull of `p` onto that of `p'`. -/
theorem conjugate_hull (hp : P.IsConjugate τ p p') : P.conjugate τ (G.hull p) = G.hull p' := by
  -- The conjugate of the hull of `p` is special, contains `p'` and has the dimension of its hull.
  obtain ⟨special, dim_eq⟩ := hG.special_conjugate τ (G.special_hull hp.left_mem)
  exact G.eq_hull_of_dim_le special ⟨p, G.mem_hull hp.left_mem, hp⟩
    (dim_eq.trans_le (hG.dim_hull_eq_of_isConjugate hp).ge)

/-- The hull of a generic point over a countable field of definition of `G` is the special closure
of the subvariety, the least special subvariety that contains it. -/
theorem isSpecialClosure_hull [Countable K] (generic : P.IsGenericPoint K W p x) :
    Zariski.IsSpecialClosure G.Special W (G.hull p) := by
  -- This holds for some generic point `q`.
  obtain ⟨q, y, other, closure, -⟩ :=
    G.exists_isGenericPoint_isSpecialClosure generic.isSubvariety K countable_empty nofun
  -- The hull of `q` contains that of its conjugate `p`, and has the same dimension.
  have ⟨special, subset⟩ := closure.1
  obtain ⟨τ, conjugate⟩ := generic.exists_isConjugate other
  rwa [← G.eq_hull_of_dim_le special (subset generic.mem)
    (hG.dim_hull_eq_of_isConjugate conjugate).le]

/-- A subvariety lies in the hull of each generic point over a countable field of definition. -/
theorem subset_hull [Countable K] (generic : P.IsGenericPoint K W p x) : W ⊆ G.hull p :=
  (hG.isSpecialClosure_hull generic).1.2

/-- If the conjugates over `K` of a point `p` lie in a set with at most `d` images in projective
space, then `p` has degree at most `d` over `K`. -/
theorem pointDegreeLE_of_imageCount_conjugates_le (hp : p ∈ P.carrier) {C : Set A}
    (few : P.imageCount C ≤ d) (conjugates : ∀ τ : Gal(ℂ/K), ∀ q, P.IsConjugate τ p q → q ∈ C) :
    P.PointDegreeLE K d p :=
  exists_hasRatiosIn_of_encard_le few fun τ =>
    have ⟨q, h⟩ := hG.exists_isConjugate τ hp
    ⟨q, conjugates τ q h, (proportional_iff_span_eq.1 h.comp_coords).symm⟩

/-! ### Sets that are cut out over `K` -/

section CutOut

variable (hV : P.IsCutOut K δ V)
include hV

/-- The cone over `V` is stable under conjugation over `K`. -/
theorem comp_mem_cone (τ : Gal(ℂ/K)) (hx : x ∈ P.cone V) : τ ∘ x ∈ P.cone V := by
  obtain ⟨p, hp, above⟩ := hx
  obtain ⟨q, conjugate⟩ := hG.exists_isConjugate τ (hV.isClosed.subset hp)
  exact ⟨q, hV.mem_of_isConjugate conjugate hp, conjugate.proportional_comp above⟩

/-- If the subvariety `V` is cut out over `K`, the vectors of its cone have transcendence degree at
most `dim V + 1` over `K`. -/
theorem pointDim_le (subvariety : P.IsSubvariety V) (hx : x ∈ P.cone V) :
    pointDim K x ≤ P.dim V + 1 := by
  -- Any `dim V + 2` coordinates have a relation `F` on the cone, so at all conjugates of `x`. If
  -- they were independent at `x`, they would specialise to the variables.
  refine pointDim_le_iff_forall_not_algebraicIndependent.2 fun c free => ?_
  obtain ⟨F, ne, mem⟩ := subvariety.coords_dependent_iff_dim_lt.2 (Nat.lt_succ_self _) c
  have zero (τ : Gal(ℂ/K)) : eval (τ ∘ x ∘ c) F = 0 :=
    (eval_rename c (τ ∘ x) F).symm.trans (mem _ (hG.comp_mem_cone hV τ hx))
  exact ne ((aeval_X_left_apply F).symm.trans
    ((free.specializesOver X).aeval_eq_zero_of_forall_conjugate zero))

/-- The conjugates over `K` of an optimal point of `V` are optimal points of `V`. -/
theorem isOptimalPoint_of_isConjugate (h : P.IsConjugate τ p p')
    (still : G.IsOptimalPoint V p) : G.IsOptimalPoint V p' := by
  -- Conjugate a subvariety `W ∋ p'` and a special set `S ⊇ W` back. All dimensions are kept.
  refine ⟨hV.mem_of_isConjugate h still.mem, fun S W hS hW subset mem codim_le => ?_⟩
  let σ := τ.symm
  have back : P.IsConjugate σ p' p := h.symm
  obtain ⟨subvariety, dim_W⟩ := hG.isSubvariety_conjugate σ hW
  obtain ⟨special, dim_S⟩ := hG.special_conjugate σ hS
  have inside : P.conjugate σ W ⊆ V ∩ P.conjugate σ S := fun q ⟨q', hq', conjugate⟩ =>
    ⟨hV.mem_of_isConjugate conjugate (subset hq').1, q', (subset hq').2, conjugate⟩
  rw [← dim_W]
  refine still.dim_eq_zero _ _ special subvariety inside ⟨p', mem, back⟩ ?_
  rwa [dim_S, dim_W, hG.dim_hull_eq_of_isConjugate back]

/-- If the optimal points of `V` have at most `d` images in projective space, each of them has
degree at most `d` over `K`. -/
theorem pointDegreeLE_of_isOptimalPoint (few : P.imageCount {p | G.IsOptimalPoint V p} ≤ d)
    (still : G.IsOptimalPoint V p) : P.PointDegreeLE K d p :=
  hG.pointDegreeLE_of_imageCount_conjugates_le (hV.isClosed.subset still.mem) few
    fun _ _ h => hG.isOptimalPoint_of_isConjugate hV h still

end CutOut

/-! ### Loci -/

/-- Let the field `K` be algebraically closed, and let `p` with the vector `x` be a generic point
over `K` of a subvariety `W` (`IsGenericPoint`). Then it is also a generic point of a subvariety
(an irreducible closed set) `Y` that is cut out over `K` in some degree, the *locus* of `p`. -/
theorem exists_locus [IsAlgClosed K] (generic : P.IsGenericPoint K W p x) :
    ∃ Y d, P.IsGenericPoint K Y p x ∧ P.IsCutOut K d Y := by
  -- Let `Y` be the zero set of the equations of `x` over `K`.
  let Y := P.zeroSet {F | ↑F.coeffs ⊆ (K : Set ℂ) ∧ eval x F = 0}
  obtain ⟨d, T, subset, cut⟩ : ∃ d, ∃ T : Finset ℂ, ↑T ⊆ (K : Set ℂ) ∧ P.IsCutOut T d Y :=
    exists_isCutOut_zeroSet fun _ => And.left
  replace cut := cut.mono subset le_rfl
  have mem : p ∈ Y := generic.subset_zeroSet (fun _ => id) generic.mem
  have specializes (y) (hy : y ∈ P.cone Y) : SpecializesOver K x y :=
    specializesOver_iff_coeffs_subset.2 fun F coeffs root => mem_ideal_zeroSet (by grind) y hy
  -- The cone holds the conjugates of `x` and consists of specialisations, so has their equations.
  have conjugates (τ : Gal(ℂ/K)) : τ ∘ x ∈ P.cone Y :=
    hG.comp_mem_cone cut τ ⟨p, mem, generic.above⟩
  have ideal_eq : P.ideal Y = vanishingIdeal ℂ (range fun τ : Gal(ℂ/K) => τ ∘ x) := by
    refine (vanishingIdeal_anti_mono (range_subset_iff.2 conjugates)).antisymm fun F hF y hy => ?_
    exact (specializes y hy).aeval_eq_zero_of_forall_conjugate (forall_mem_range.1 hF)
  have subvariety : P.IsSubvariety Y := by
    rw [isSubvariety_iff, ideal_eq]
    exact ⟨isClosed_zeroSet, isPrime_vanishingIdeal_conjugates⟩
  exact ⟨Y, _, ⟨subvariety, mem, generic.above, specializes⟩, cut⟩

variable [Countable K] (hV : P.IsCutOut K δ V)
include hV

/-- Over a countable algebraically closed field `K`, a point `p` of `V` lies on a subvariety that is
cut out over `K` and lies in `V` and in the hull of `p`, namely its locus. -/
theorem exists_locus_subset [IsAlgClosed K] (hp : p ∈ V) :
    ∃ Y d, P.IsSubvariety Y ∧ P.IsCutOut K d Y ∧ p ∈ Y ∧ Y ⊆ V ∩ G.hull p :=
  have ⟨_, _, line⟩ := exists_isGenericPoint_of_mem (hV.isClosed.subset hp) K
  have ⟨Y, d, locus, cut⟩ := hG.exists_locus line
  ⟨Y, d, locus.isSubvariety, cut, locus.mem,
    subset_inter (locus.subset_of_isCutOut_of_mem hV hp) (hG.subset_hull locus)⟩

/-- An optimal point of a set `V` cut out over a countable field `K` is algebraic over `K`: there is
a least `d` such that it has degree at most `d` over `K`. -/
theorem exists_isLeast_pointDegreeLE (still : G.IsOptimalPoint V p) :
    ∃ d, IsLeast {d | P.PointDegreeLE K d p} d := by
  -- Its locus `Y` over the algebraic closure `L` lies in `V` and in the hull, so is a point.
  let L := algebraicClosure K ℂ
  have hp := hV.isClosed.subset still.mem
  replace hG := hG.extendScalars L
  obtain ⟨Y, _, hY, cut, mem, subset⟩ := hG.exists_locus_subset (hV.extendScalars L) still.mem
  have point : P.dim Y = 0 := still.dim_eq_zero _ Y (G.special_hull hp) hY subset mem le_self_add
  -- The conjugates of `p` over `L` lie over points `q` of `Y`, which have the same image as `p`. So
  -- the coordinate ratios lie in `L`, and those of a chart form an algebraic coordinate vector.
  have algebraic : HasRatiosIn L (P.coords p) := by
    refine .of_forall_ringEquiv fun τ fixes => ?_
    obtain ⟨q, hq : q ∈ Y, above : Proportional (P.coords q) (τ ∘ P.coords p)⟩ :=
      hG.comp_mem_cone cut (.ofRingEquiv fixes) ⟨p, mem, .rfl⟩
    exact (hY.proportional_of_dim_eq_zero point mem hq).trans above
  obtain ⟨i, ne⟩ := exists_coords_ne_zero hp
  exact ⟨_, isLeast_csInf ⟨_, pointDegreeLE_finrank_adjoin (.div ne) (algebraic · i)⟩⟩

/-! ### Optimal subvarieties over an algebraically closed field -/

variable [IsAlgClosed K] (hW : P.IsOptimal G.Special V W)
include hW

/-- If `V` is cut out over a countable algebraically closed field, so are its optimal
subvarieties. -/
theorem exists_isCutOut_of_isOptimal : ∃ d, P.IsCutOut K d W := by
  -- It is a component of `V ∩ hull p` for a generic point `p`, and the locus `Y` of `p` lies
  -- between.
  obtain ⟨p, x, generic⟩ := IsSubvariety.exists_isGenericPoint hW.isSubvariety K
  obtain ⟨Y, d, hY, cut, mem, subset⟩ := hG.exists_locus_subset hV (hW.subset generic.mem)
  have component : P.IsComponent W (V ∩ G.hull p) :=
    hW.isComponent P.isNoetherian (hG.isSpecialClosure_hull generic)
  obtain rfl : W = Y :=
    component.eq_of_le ⟨hY, subset⟩ (generic.subset_of_isCutOut_of_mem cut mem)
  exact ⟨d, cut⟩

/-- **Optimal subvarieties give optimal points.** Let `p`, with coordinate vector `x`, be a generic
point of an optimal subvariety `W` over the countable algebraically closed field `K`. If more than
`dim W` entries `t = x ∘ j` are algebraically independent over `K`, then `p` is an optimal point of
the intersection of `V` with the linear section given by `j` and `t`. -/
theorem isOptimalPoint_linearSection (generic : P.IsGenericPoint K W p x) {ι : Type} [Fintype ι]
    {j : ι → P.κ} (free : AlgebraicIndependent K (x ∘ j)) (many : P.dim W < Fintype.card ι) :
    G.IsOptimalPoint (P.linearSection j (x ∘ j) ∩ V) p := by
  have mem_slice : p ∈ P.linearSection j (x ∘ j) :=
    (mem_linearSection_iff generic.mem_carrier generic.above).2 fun _ _ => mul_comm ..
  -- Let `Z` pass through `p` in the section and in `V ∩ T`. Take a generic point `q` of `Z` over
  -- `L = K(t)`. Its locus `Y` over `K` lies in `V ∩ T` and contains `Z`, hence `p` and `W`.
  refine ⟨⟨mem_slice, hW.subset generic.mem⟩,
    fun T Z hT hZ subset hp (codim_Z : P.dim T ≤ G.hullDim p + P.dim Z) => ?_⟩
  let L := adjoin K (range (x ∘ j))
  obtain ⟨q, y, point⟩ := hZ.exists_isGenericPoint L.toSubfield
  obtain ⟨⟨in_slice, in_V⟩, in_T⟩ := subset point.mem
  obtain ⟨Y, _, hY, cut, in_Y, in_hull⟩ := hG.exists_locus_subset hV in_V
  have inside : Y ⊆ V ∩ T := in_hull.trans (inter_subset_inter_right _ (G.hull_subset hT in_T))
  have Z_subset : Z ⊆ Y := point.restrictScalars.subset_of_isCutOut_of_mem cut in_Y
  have W_subset : W ⊆ Y := generic.subset_of_isCutOut_of_mem cut (Z_subset hp)
  -- The vector `y` of `q` specialises to `x`, so `y ∘ j ≠ 0`, and `t` is a multiple `c • y ∘ j`.
  obtain ⟨a⟩ := Fintype.card_pos_iff.1 many.pos
  have ne : y (j a) ≠ 0 := fun zero => free.ne_zero a <| by
    simpa [zero] using point.specializes x ⟨p, hp, generic.above⟩ (X (j a))
  obtain ⟨c, multiple⟩ : ∃ c : ℂ, x ∘ j = c • y ∘ j :=
    (Pi.exists_eq_smul_iff_forall_mul_eq (Function.ne_iff.2 ⟨a, ne⟩)).2
      ((mem_linearSection_iff point.mem_carrier point.above).1 in_slice)
  -- Transcendence degrees add, so `dim W + dim Z ≤ dim Y`.
  have dim_add := calc Fintype.card ι + P.dim Z
    _ < Fintype.card ι + pointDim L y := add_lt_add_right point.dim_lt_pointDim _
    _ = pointDim K (Sum.elim (x ∘ j) y) := by rw [pointDim_sum_elim, free.pointDim_eq_card]
    _ ≤ pointDim K (Sum.elim y ![c]) :=
      pointDim_le_of_mem_adjoin (by simp [multiple, mul_mem, mem_adjoin_of_mem])
    _ ≤ P.dim Y + 1 + 1 := by
      grw [pointDim_sum_elim, pointDim_le_fintypeCard ![c], Fintype.card_fin,
        hG.pointDim_le cut hY ⟨q, in_Y, point.above⟩]
  -- Hence the codimension of `Y` in `T` is at most the defect of `W`. So `Y = W`, and `Z` is a
  -- point.
  have codim_Y : P.dim T + P.dim W ≤ G.hullDim p + P.dim Y := by omega
  obtain rfl : W = Y := by
    by_contra ne
    linarith [hW.defect_lt_codim hY (W_subset.ssubset_of_ne ne) hT inside,
      (hG.isSpecialClosure_hull generic).defect_eq P.isNoetherian]
  show P.dim Z = 0
  omega

/-- If the coordinate ratios of a generic point over `K` of an optimal subvariety lie in `K`, it is
an optimal point. -/
theorem isOptimalPoint_of_hasRatiosIn (generic : P.IsGenericPoint K W p x)
    (rational : HasRatiosIn K (P.coords p)) : G.IsOptimalPoint V p := by
  -- The point is optimal in the section by a transcendence basis `j` among the entries of `x`.
  obtain ⟨j, free⟩ := generic.exists_algebraicIndependent
  have still : G.IsOptimalPoint (P.linearSection j (x ∘ j) ∩ V) p :=
    hG.isOptimalPoint_linearSection hV hW generic free (by simp)
  -- Any two members are proportional over `K`, so equal. Hence the section imposes no condition.
  have single (a b : Fin (P.dim W + 1)) : a = b := by
    let c : K := ⟨x (j a) / x (j b), generic.above.div_eq (j a) (j b) ▸ rational ..⟩
    have multiple : (1 : K) • x (j a) = c • x (j b) :=
      (one_smul ..).trans (div_mul_cancel₀ _ (free.ne_zero b)).symm
    exact free.linearIndependent.eq_of_smul_apply_eq_smul_apply 1 c a b one_ne_zero multiple
  have whole : V ⊆ P.linearSection j (x ∘ j) :=
    fun q hq => ⟨hV.isClosed.subset hq, fun a b => by rw [single a b]⟩
  rwa [inter_eq_right.2 whole] at still

end IsDefinedOver

end QuasiProjectiveModel.SpecialStructure

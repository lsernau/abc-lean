import Lib.CommAlg.Affine.GenericPoint
import Lib.Complex.Variety.ProperImmersion
import Lib.Elimination.Variety.Bezout
import Lib.Optimal.Projective.Basic
import Lib.Projective.Cone.Basic

/-!
# Closed sets and their cones

This file proves the dictionary between closed sets and homogeneous ideals, and basic dimension
theory, for a model `P`: a set `X` with homogeneous coordinates `θ`, not necessarily injective,
whose image in projective space is locally closed. The *cone* over `W ⊆ X` consists of the nonzero
multiples of the vectors `θ p`, `p ∈ W`, and `P.ideal W` is the ideal of the polynomials that vanish
on it.

A closed set is determined by its ideal, so the closed sets form a noetherian space
(`isNoetherian`), and it is irreducible exactly when the ideal is prime (`isSubvariety_iff`). By
Krull's principal ideal theorem, `dim W + 1` is the transcendence degree of a generic point of the
cone over a subvariety `W` (`IsSubvariety.dim_add_one`), and if `H` is locally the zero set of one
form, each component of `W ∩ H` has dimension at least `dim W - 1` (`isHypersurface`). Last comes a
criterion for an analytically parametrised set to give a subvariety (`isSubvariety_orbit`). The
later files of `Lib.Optimal.Projective` and the models of Hermitian domains rest on this file.

Reference: Hartshorne, Algebraic Geometry, 1977.
-/

open MvPolynomial Pointwise Set

/-- A homogeneous polynomial vanishes at a vector if and only if it vanishes at a given nonzero
multiple of it. -/
theorem Proportional.eval_eq_zero_iff {κ : Type} {x y : κ → ℂ} (h : Proportional x y)
    {F : MvPolynomial κ ℂ} {k : ℕ} (hF : F.IsHomogeneous k) : eval x F = 0 ↔ eval y F = 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  simp [hF.eval_smul, hs]

namespace QuasiProjectiveModel

variable {A : Type} {P : QuasiProjectiveModel A} {V W Y Z : Set A} {p : A}

theorem exists_coords_ne_zero (hp : p ∈ P.carrier) : ∃ i₀, P.coords p i₀ ≠ 0 :=
  Function.ne_iff.1 (P.ne_zero p hp)

/-! ### The ideal of a cone -/

variable {F : MvPolynomial P.κ ℂ} {𝒢 : Set (MvPolynomial P.κ ℂ)} {k : ℕ}

theorem eval_eq_zero_of_mem_ideal (hF : F ∈ P.ideal W) (hp : p ∈ W) : eval (P.coords p) F = 0 :=
  hF _ ⟨p, hp, .rfl⟩

theorem ideal_anti (hVW : V ⊆ W) : P.ideal W ≤ P.ideal V :=
  vanishingIdeal_anti_mono (coneOver_mono hVW)

/-- A polynomial vanishes on the cone over `W` if and only if it vanishes on the line over each
point of `W`. -/
theorem mem_ideal_iff : F ∈ P.ideal W ↔ ∀ p ∈ W, F ∈ P.ideal {p} :=
  ⟨fun hF _ hp => ideal_anti (singleton_subset_iff.2 hp) hF,
    fun hF x ⟨p, hp, above⟩ => hF p hp x ⟨p, rfl, above⟩⟩

theorem ideal_empty : P.ideal ∅ = ⊤ := by simp [ideal, coneOver, vanishingIdeal_empty]

theorem ideal_union : P.ideal (Y ∪ Z) = P.ideal Y ⊓ P.ideal Z := by
  ext
  simp [coneOver, or_and_right, exists_or, or_imp, forall_and]

/-- The ideal of a point is prime. -/
theorem isPrime_ideal_singleton : (P.ideal {p}).IsPrime := by
  -- The cone over `p` is the image of the punctured plane under `t ↦ t θ p`.
  have line : P.cone {p} = (fun t : ℂ => t • P.coords p) '' {0}ᶜ := by
    ext
    simp [coneOver, Proportional, eq_comm]
  rw [ideal, line]
  exact AnalyticOnNhd.isPrime_vanishingIdeal_image (fun _ _ => by fun_prop) isOpen_compl_singleton
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 0)

/-! ### Closed sets -/

theorem subset_zeroSet_iff : W ⊆ P.zeroSet 𝒢 ↔ W ⊆ P.carrier ∧ ∀ F ∈ 𝒢, F ∈ P.ideal W := by
  grind [zeroSet, mem_ideal_iff (W := W)]

theorem mem_ideal_zeroSet (hF : F ∈ 𝒢) : F ∈ P.ideal (P.zeroSet 𝒢) :=
  (subset_zeroSet_iff.1 subset_rfl).2 F hF

theorem mem_zeroSet_singleton (hF : F.IsHomogeneous k) :
    p ∈ P.zeroSet {F} ↔ p ∈ P.carrier ∧ eval (P.coords p) F = 0 := by
  simp [zeroSet, hF.mem_vanishingIdeal_coneOver_iff, -mem_vanishingIdeal_iff]

theorem isClosed_zeroSet : P.IsClosed (P.zeroSet 𝒢) := ⟨𝒢, rfl⟩

theorem zeroSet_one : P.zeroSet {1} = ∅ := by
  simp [zeroSet, isPrime_ideal_singleton.one_notMem, -mem_vanishingIdeal_iff]

/-- A point of `X` is a zero of `𝒢` if and only if its prime ideal contains the ideal that `𝒢`
spans. -/
theorem zeroSet_eq : P.zeroSet 𝒢 = {p ∈ P.carrier | Ideal.span 𝒢 ≤ P.ideal {p}} :=
  sep_ext_iff.2 fun _ _ => Ideal.span_le.symm

/-- A union of two zero sets is the zero set of the products of equations. -/
theorem zeroSet_mul {ℋ} : P.zeroSet (𝒢 * ℋ) = P.zeroSet 𝒢 ∪ P.zeroSet ℋ := by
  -- A prime ideal contains a product of ideals if and only if it contains a factor.
  simp only [zeroSet_eq, ← Ideal.span_mul_span, isPrime_ideal_singleton.mul_le, sep_or]

/-- A finite union of zero sets is the zero set of the products of one equation of each. -/
theorem zeroSet_prod {ι : Type} (I : Finset ι) (𝒢 : ι → Set (MvPolynomial P.κ ℂ)) :
    P.zeroSet (∏ i ∈ I, 𝒢 i) = ⋃ i ∈ I, P.zeroSet (𝒢 i) := by
  ext
  simp [zeroSet_eq, ← Ideal.prod_span, isPrime_ideal_singleton.prod_le]

theorem IsClosed.inter (hV : P.IsClosed V) (hW : P.IsClosed W) : P.IsClosed (V ∩ W) := by
  obtain ⟨𝒢, rfl⟩ := hV
  obtain ⟨ℋ, rfl⟩ := hW
  exact ⟨𝒢 ∪ ℋ, by grind [zeroSet]⟩

theorem IsClosed.subset (hV : P.IsClosed V) : V ⊆ P.carrier := by
  obtain ⟨𝒢, rfl⟩ := hV
  exact sep_subset _ _

/-- For a point `p` of `X` outside the zero set of `𝒢`, some homogeneous component of a member of
`𝒢` is nonzero at `p`. Like all such components it vanishes on the zero set. -/
theorem exists_homogeneousComponent (hp : p ∈ P.carrier) (notMem : p ∉ P.zeroSet 𝒢) :
    ∃ F ∈ 𝒢, ∃ k, homogeneousComponent k F ∈ P.ideal (P.zeroSet 𝒢) ∧
      eval (P.coords p) (homogeneousComponent k F) ≠ 0 := by
  obtain ⟨F, hF, fails⟩ := not_forall₂.1 (mt (And.intro hp) notMem)
  obtain ⟨k, ne⟩ : ∃ k, eval (P.coords p) (homogeneousComponent k F) ≠ 0 := by
    simpa using mem_vanishingIdeal_coneOver_iff.not.1 fails
  exact ⟨F, hF, k, homogeneousComponent_mem_vanishingIdeal_coneOver (mem_ideal_zeroSet hF) k, ne⟩

/-- A point `p` of `X` lies in the closed set `W` if some nonzero multiple of `θ p` is a zero of the
ideal of `W`. -/
theorem IsClosed.mem_of_proportional_of_mem_zeroLocus (hW : P.IsClosed W) (hp : p ∈ P.carrier)
    {x : P.κ → ℂ} (above : Proportional (P.coords p) x) (zero : x ∈ zeroLocus ℂ (P.ideal W)) :
    p ∈ W := by
  obtain ⟨𝒢, rfl⟩ := hW
  by_contra notMem
  obtain ⟨F, -, k, mem, ne⟩ := exists_homogeneousComponent hp notMem
  exact ne ((above.eval_eq_zero_iff (homogeneousComponent_isHomogeneous k F)).2 (zero _ mem))

/-- If a closed set contains `p`, it contains every point of `X` with the same image in projective
space. -/
theorem IsClosed.mem_of_proportional {q : A} (hV : P.IsClosed V) (hp : p ∈ V) (hq : q ∈ P.carrier)
    (h : Proportional (P.coords p) (P.coords q)) : q ∈ V :=
  hV.mem_of_proportional_of_mem_zeroLocus hq .rfl fun _ hF => hF _ ⟨p, hp, h⟩

/-- A subset of `X` is closed if it contains every point of `X` at which its ideal vanishes. -/
theorem isClosed_of_forall (subset : W ⊆ P.carrier)
    (mem : ∀ p ∈ P.carrier, P.coords p ∈ zeroLocus ℂ (P.ideal W) → p ∈ W) : P.IsClosed W := by
  refine ⟨P.ideal W, (subset_zeroSet_iff.2 ⟨subset, fun _ => id⟩).antisymm fun p hp => ?_⟩
  exact mem p hp.1 fun F hF => eval_eq_zero_of_mem_ideal (hp.2 F hF) rfl

/-- The cone over a closed set is open in its Zariski closure. -/
theorem IsClosed.isZariskiOpenIn_cone (hW : P.IsClosed W) :
    (P.cone W).IsZariskiOpenIn (zeroLocus ℂ (P.ideal W)) :=
  P.locallyClosed.mono (zeroLocus_anti_mono (ideal_anti hW.subset)) (coneOver_mono hW.subset)
    fun _ ⟨⟨q, hq, above⟩, zero⟩ =>
      ⟨q, hW.mem_of_proportional_of_mem_zeroLocus hq above zero, above⟩

/-- Let `S` be an irreducible set in the cone over `X`. A Zariski open part of its closure is a
finite étale cover of an open subset of `ℂ^d` (`EtaleChart`) that lies in the cone, and on which
each coordinate is zero or a unit. -/
theorem exists_etaleChart {S} [prime : (vanishingIdeal ℂ S).IsPrime]
    (subset : S ⊆ P.cone P.carrier) :
    ∃ c : EtaleChart (vanishingIdeal ℂ S), (∀ z, c.φ.coords z ∈ P.cone P.carrier) ∧
      ∀ k, c.φ (X k) = 0 ∨ IsUnit (c.φ (X k)) := by
  -- Keep off the boundary of the cone, which lies on `g = 0`, and off the coordinate hyperplanes.
  classical
  obtain ⟨x, hx⟩ : S.Nonempty := by
    by_contra! rfl
    exact prime.ne_top vanishingIdeal_empty
  set I := vanishingIdeal ℂ S
  obtain ⟨g, g_ne : eval x g ≠ 0, mem_cone⟩ := P.locallyClosed x (subset hx)
  have g_notMem : g ∉ I := fun mem => g_ne (mem x hx)
  -- The product of `g` and the coordinates outside the prime `I` is outside `I`, so these are units
  -- on some chart.
  have notMem : g * ∏ k with X k ∉ I, X k ∉ I := by
    simpa [prime.mul_mem_iff_mem_or_mem, Ideal.IsPrime.prod_mem_iff] using g_notMem
  obtain ⟨c, unit⟩ := MvPolynomial.exists_etaleChart notMem
  obtain ⟨inside, units⟩ : IsUnit (c.φ g) ∧ ∀ k, X k ∉ I → IsUnit (c.φ (X k)) := by
    simpa [IsUnit.prod_iff] using unit
  have in_closure (z) : c.φ.coords z ∈ zeroLocus ℂ (vanishingIdeal ℂ (P.cone P.carrier)) :=
    zeroLocus_anti_mono (vanishingIdeal_anti_mono subset) (c.coords_mem_zeroLocus z)
  exact ⟨c,
    fun z => mem_cone _ (in_closure z) ((c.φ.eval_coords z g).trans_ne (inside.map z).ne_zero),
    fun k => (em (X k ∈ I)).imp (c.ker_eq.ge ·) (units k)⟩

/-- For closed sets, `V ⊆ W` if and only if the ideal of `W` is contained in that of `V`. -/
theorem IsClosed.ideal_le_iff (hV : P.IsClosed V) (hW : P.IsClosed W) :
    P.ideal W ≤ P.ideal V ↔ V ⊆ W :=
  ⟨fun le _ hp => hW.mem_of_proportional_of_mem_zeroLocus (hV.subset hp) .rfl
    fun _ hF => eval_eq_zero_of_mem_ideal (le hF) hp, ideal_anti⟩

/-- A closed set is determined by its ideal. -/
theorem injOn_ideal : InjOn P.ideal {W | P.IsClosed W} := fun _ hV _ hW eq =>
  ((IsClosed.ideal_le_iff hV hW).1 eq.ge).antisymm ((IsClosed.ideal_le_iff hW hV).1 eq.le)

/-- A smaller closed set has a larger ideal. -/
theorem strictAntiOn_ideal : StrictAntiOn P.ideal {W | P.IsClosed W} :=
  AntitoneOn.strictAntiOn_of_injOn (fun _ _ _ _ => ideal_anti) injOn_ideal

/-- A closed set is irreducible exactly when the ideal of its cone is prime. -/
theorem isSubvariety_iff : P.IsSubvariety W ↔ P.IsClosed W ∧ (P.ideal W).IsPrime := by
  constructor
  · -- If `F G` vanishes on `W`, then the zero sets of `F` and `G` cover `W`.
    rintro ⟨closed, ⟨p, hp⟩, irreducible⟩
    have ne_top : P.ideal W ≠ ⊤ :=
      ne_top_of_le_ne_top isPrime_ideal_singleton.ne_top (ideal_anti (singleton_subset_iff.2 hp))
    refine ⟨closed, ne_top, fun {F G} vanish ↦ ?_⟩
    have cover : W ⊆ P.zeroSet {F} ∪ P.zeroSet {G} := by
      simpa [← zeroSet_mul, subset_zeroSet_iff, IsClosed.subset closed] using vanish
    simpa [subset_zeroSet_iff, IsClosed.subset closed, -mem_vanishingIdeal_iff]
      using irreducible _ _ isClosed_zeroSet isClosed_zeroSet cover
  · -- If `Y ∪ Z` covers `W`, then the prime ideal of `W` contains that of `Y` or that of `Z`.
    rintro ⟨closed, prime⟩
    have nonempty : W.Nonempty := by
      by_contra! rfl
      exact prime.ne_top ideal_empty
    refine ⟨closed, nonempty, fun Y Z hY hZ cover ↦ ?_⟩
    rw [← closed.ideal_le_iff hY, ← closed.ideal_le_iff hZ, ← prime.inf_le, ← ideal_union]
    exact ideal_anti cover

/-- Given countably many polynomials, the cone over a subvariety has a vector at which only those of
them that are equations of the subvariety vanish. -/
theorem IsSubvariety.exists_mem_cone_forall_mem (hW : P.IsSubvariety W) (countable : 𝒢.Countable) :
    ∃ x ∈ P.cone W, ∀ F ∈ 𝒢, eval x F = 0 → F ∈ P.ideal W := by
  have prime := (isSubvariety_iff.1 hW).2
  -- Where `g ≠ 0` the cone agrees with its Zariski closure, so add `g` to the polynomials.
  obtain ⟨p, hp⟩ := hW.nonempty
  obtain ⟨g, ne, mem_cone⟩ := hW.isClosed.isZariskiOpenIn_cone _ ⟨p, hp, .rfl⟩
  have notMem : g ∉ P.ideal W := fun mem ↦ ne (eval_eq_zero_of_mem_ideal mem hp)
  obtain ⟨x, hx, general⟩ := exists_mem_zeroLocus_forall_mem (P.ideal W) (countable.insert g)
  exact ⟨x, mem_cone x hx (mt (general g (.inl rfl)) notMem), fun F hF => general F (.inr hF)⟩

/-! ### The generic point of a cone -/

variable (P) in
/-- A generic point of the cone over `W`: a vector over the algebraic closure of a rational function
field over `ℂ` that satisfies exactly the equations of `W`. There is one if `W` is a subvariety
(`IsSubvariety.ker_coneGenericPoint`); if there is none, the value is arbitrary. -/
noncomputable def coneGenericPoint (W : Set A) :
    P.κ → AlgebraicClosure (FractionRing (MvPolynomial P.κ ℂ)) :=
  Classical.epsilon fun w => RingHom.ker (aeval w) = P.ideal W

namespace IsSubvariety

variable (hW : P.IsSubvariety W)
include hW

/-- The polynomials that vanish at the generic point of the cone over a subvariety are exactly the
equations of the subvariety. -/
theorem ker_coneGenericPoint : RingHom.ker (aeval (P.coneGenericPoint W)) = P.ideal W :=
  have := (isSubvariety_iff.1 hW).2
  Classical.epsilon_spec <|
    ((algebraicIndependent_X_algebraicClosure P.κ ℂ).exists_ker_aeval_eq _).imp fun _ => And.left

/-- A vector with more equations than the subvariety `W` has smaller transcendence degree than the
generic point of the cone over `W`, as a specialisation that keeps this degree can be reversed. -/
theorem pointDim_lt {L : Type} [Field L] [Algebra ℂ L] {x : P.κ → L}
    (lt : P.ideal W < RingHom.ker (aeval x)) :
    pointDim ℂ x < pointDim ℂ (P.coneGenericPoint W) := by
  rw [← hW.ker_coneGenericPoint] at lt
  exact not_le.1 (mt (SpecializesOver.symm_of_pointDim_le lt.le) lt.not_ge)

/-- The generic point of the cone over a subvariety has positive transcendence degree over `ℂ`. -/
theorem pointDim_pos : 0 < pointDim ℂ (P.coneGenericPoint W) := by
  -- A vector `θ p` of the cone has an equation that fails at `2 θ p`.
  obtain ⟨p, hp⟩ := hW.nonempty
  obtain ⟨i, ne⟩ := exists_coords_ne_zero (IsClosed.subset hW.isClosed hp)
  have fails : X i - C (P.coords p i) ∉ P.ideal W :=
    fun mem => by simpa [two_mul, ne] using mem _ ⟨p, hp, 2, two_ne_zero, rfl⟩
  have more : P.ideal W < RingHom.ker (aeval (P.coords p)) :=
    ⟨fun _ hF => eval_eq_zero_of_mem_ideal hF hp, fun le => fails (le (by simp))⟩
  exact (hW.pointDim_lt more).pos

/-- If the generic point of the cone over a subvariety `W` has transcendence degree above one, then
each point `p` of `W` lies on a hyperplane that does not contain `W`: some linear form vanishes at
the coordinates of `p` and is not in the ideal of `W`. -/
theorem exists_hyperplane (hp : p ∈ W) (lt : 1 < pointDim ℂ (P.coneGenericPoint W)) :
    ∃ F, IsHomogeneous F 1 ∧ eval (P.coords p) F = 0 ∧ F ∉ P.ideal W := by
  -- Otherwise all coordinates of the generic point `x` are multiples of one of them.
  obtain ⟨i, ne⟩ := exists_coords_ne_zero (IsClosed.subset hW.isClosed hp)
  rw [← hW.ker_coneGenericPoint]
  set x := P.coneGenericPoint W
  by_contra! vanish
  have multiple (j) : (P.coords p j / P.coords p i) • x i = x j := by
    simpa [sub_eq_zero, Algebra.smul_def] using vanish (C (P.coords p j / P.coords p i) * X i - X j)
      ((isHomogeneous_C_mul_X _ i).sub (isHomogeneous_X _ j)) (by simp [ne])
  have le : pointDim ℂ x ≤ pointDim ℂ ![x i] :=
    pointDim_le_of_mem_adjoin fun j => by
      simp [← multiple j, SMulMemClass.smul_mem, IntermediateField.mem_adjoin_of_mem]
  exact lt.not_ge (le.trans (pointDim_le_fintypeCard _))

end IsSubvariety

/-- If `W ⊂ Z` are subvarieties, the generic point of the cone over `W` has smaller transcendence
degree than that of the cone over `Z`. -/
theorem strictMonoOn_pointDim :
    StrictMonoOn (fun W => pointDim ℂ (P.coneGenericPoint W)) {W | P.IsSubvariety W} := by
  intro W (hW : P.IsSubvariety W) Z (hZ : P.IsSubvariety Z) hWZ
  refine hZ.pointDim_lt ?_
  rw [hW.ker_coneGenericPoint]
  exact strictAntiOn_ideal hW.isClosed hZ.isClosed hWZ

variable (P) in
/-- The closed sets of a quasi-projective model are those of a noetherian space of finite
dimension. -/
theorem isNoetherian : Zariski.IsNoetherian P.IsClosed P.carrier where
  subset _ := IsClosed.subset
  univ := ⟨∅, by simp [zeroSet]⟩
  empty := ⟨{1}, zeroSet_one.symm⟩
  union := by
    rintro _ _ ⟨𝒢, rfl⟩ ⟨ℋ, rfl⟩
    exact ⟨_, zeroSet_mul.symm⟩
  inter _ _ := IsClosed.inter
  isWF := -- The polynomial ring is noetherian.
    (strictAntiOn_iff_strictAnti.1 strictAntiOn_ideal).wellFoundedLT
  bddAbove _ := ⟨Fintype.card P.κ, Zariski.mem_upperBounds_chainLengths strictMonoOn_pointDim
    fun _ _ _ => pointDim_le_fintypeCard _⟩

/-! ### Components, and Krull's theorem -/

/-- Let `𝔞` be an ideal of equations of the closed set `Z` such that the cone over `Z` is open in
the zero locus of `𝔞`. Then the ideal of each component `Y` of `Z` is a minimal prime over `𝔞`. -/
theorem IsComponent.mem_minimalPrimes_of_isZariskiOpenIn (hY : P.IsComponent Y Z)
    (hZ : P.IsClosed Z) {𝔞 : Ideal (MvPolynomial P.κ ℂ)} (le : 𝔞 ≤ P.ideal Z)
    (locally : (P.cone Z).IsZariskiOpenIn (zeroLocus ℂ 𝔞)) : P.ideal Y ∈ 𝔞.minimalPrimes := by
  -- Take a neighbourhood `h ≠ 0` of a point `p` of `Y`. A smaller prime `I` over `𝔞` holds the
  -- equations `F` of `Z`: it holds `h F` by the Nullstellensatz, but not `h`.
  obtain ⟨p, hp⟩ := hY.isSubvariety.nonempty
  obtain ⟨h, ne, mem_cone⟩ := locally _ ⟨p, hY.subset hp, .rfl⟩
  obtain ⟨closed, Y_prime⟩ := isSubvariety_iff.1 hY.isSubvariety
  refine ⟨⟨Y_prime, le.trans (ideal_anti hY.subset)⟩, fun I ⟨prime, le_I⟩ I_le => ?_⟩
  have Z_le : P.ideal Z ≤ I := fun F hF => by
    have product : h * F ∈ vanishingIdeal ℂ (zeroLocus ℂ I) := fun x hx => by
      rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
      exact fun off => hF x (mem_cone x (zeroLocus_anti_mono le_I hx) off)
    rw [IsPrime.vanishingIdeal_zeroLocus] at product
    exact (prime.mem_or_mem product).resolve_left fun mem =>
      ne (eval_eq_zero_of_mem_ideal (I_le mem) hp)
  -- So it holds those of a subvariety `W` of `Z`. This contains `Y`, hence is `Y`.
  obtain ⟨W, subset, hW, W_le : P.ideal W ≤ I, -⟩ :=
    P.isNoetherian.exists_isSubvariety_of_prime (P.ideal · ≤ I)
      (by simp [ideal_empty, prime.ne_top]) (by simp [ideal_union, prime.inf_le]) hZ Z_le
  rwa [hY.eq_of_le ⟨hW, subset⟩ ((closed.ideal_le_iff hW.isClosed).1 (W_le.trans I_le))]

/-- **Krull's theorem on cones.** Let `Y` be a component of the intersection of the subvariety `W`
with the zero set of a form. Then the transcendence degree over `ℂ` (`pointDim`) of the generic
point of the cone over `W` exceeds that for `Y` by at most one. -/
theorem IsSubvariety.pointDim_le_add_one (hW : P.IsSubvariety W) (hF : F.IsHomogeneous k)
    (hY : P.IsComponent Y (W ∩ P.zeroSet {F})) :
    pointDim ℂ (P.coneGenericPoint W) ≤ pointDim ℂ (P.coneGenericPoint Y) + 1 := by
  -- It is enough that the ideal of `Y` is a minimal prime over `𝔞`.
  let 𝔞 := P.ideal W ⊔ .span {F}
  suffices P.ideal Y ∈ 𝔞.minimalPrimes from krull_principal_ideal (f := F) <| by
    rwa [hW.ker_coneGenericPoint, ker_coneGenericPoint hY.isSubvariety]
  have closed : P.IsClosed W := hW.isClosed
  set Z := W ∩ P.zeroSet {F}
  have le : 𝔞 ≤ P.ideal Z := sup_le (ideal_anti inter_subset_left)
    (Ideal.span_le.2 (subset_zeroSet_iff.1 inter_subset_right).2)
  -- If a zero `y` of `𝔞` lies over a point `q` of `W`, then `F` vanishes at `q`.
  have trace : P.cone W ∩ zeroLocus ℂ 𝔞 ⊆ P.cone Z := by
    rintro y ⟨⟨q, hq, above⟩, hy⟩
    have zero : eval (P.coords q) F = 0 :=
      (above.eval_eq_zero_iff hF).2 (hy F (Ideal.mem_sup_right (Ideal.mem_span_singleton_self F)))
    exact ⟨q, ⟨hq, (mem_zeroSet_singleton hF).2 ⟨closed.subset hq, zero⟩⟩, above⟩
  -- The cone over `W` is open in its closure, so its trace is open in the zero locus of `𝔞`.
  have locally : (P.cone Z).IsZariskiOpenIn (zeroLocus ℂ 𝔞) := closed.isZariskiOpenIn_cone.mono
    (zeroLocus_anti_mono le_sup_left) (coneOver_mono inter_subset_left) trace
  exact hY.mem_minimalPrimes_of_isZariskiOpenIn (closed.inter isClosed_zeroSet) le locally

/-- The generic point of the cone over a subvariety of dimension `n` has transcendence degree
`n + 1` over `ℂ`. -/
theorem IsSubvariety.dim_add_one (hW : P.IsSubvariety W) :
    P.dim W + 1 = pointDim ℂ (P.coneGenericPoint W) := by
  -- This degree is positive and strictly increasing. For the other inequality induct on `dim W`.
  refine (Zariski.dim_add_le_of_strictMonoOn (fun _ => pointDim_pos) strictMonoOn_pointDim
    hW).antisymm ?_
  induction dim_eq : P.dim W using Nat.strong_induction_on generalizing W with | _ n ih
  by_contra! large
  -- If the degree exceeds one, cut `W` by a hyperplane through a point that does not contain `W`.
  obtain ⟨p, hp⟩ := hW.nonempty
  obtain ⟨F, linear, root, notMem⟩ := hW.exists_hyperplane hp (by omega)
  have closed : P.IsClosed W := hW.isClosed
  obtain ⟨Y, hY, mem⟩ := P.isNoetherian.exists_isComponent_mem (closed.inter isClosed_zeroSet)
    ⟨hp, (mem_zeroSet_singleton linear).2 ⟨closed.subset hp, root⟩⟩
  have proper : ¬W ⊆ P.zeroSet {F} := fun le => notMem ((subset_zeroSet_iff.1 le).2 F rfl)
  have smaller : P.dim Y < n := dim_eq ▸ P.isNoetherian.dim_lt_dim hY.isSubvariety hW
    (hY.subset.trans_ssubset (inter_ssubset_left_iff.2 proper))
  -- On the component `Y` of the section the degree has dropped by at most one.
  linarith [hW.pointDim_le_add_one linear hY, ih _ smaller hY.isSubvariety rfl]

/-- A subvariety has dimension less than `m` if and only if any `m + 1` homogeneous coordinates
satisfy a nonzero polynomial relation on its cone. -/
theorem IsSubvariety.coords_dependent_iff_dim_lt (hW : P.IsSubvariety W) {m : ℕ} :
    (∀ j : Fin (m + 1) → P.κ, ∃ Q ≠ 0, rename j Q ∈ P.ideal W) ↔ P.dim W < m := by
  rw [Nat.lt_iff_add_one_le, hW.dim_add_one, pointDim_le_iff_forall_not_algebraicIndependent]
  simp [algebraicIndependent_iff, ← hW.ker_coneGenericPoint, aeval_rename, and_comm]

/-- **Krull's theorem.** A set `H` that is locally the zero set of one form is closed and cuts each
subvariety in codimension at most one (`IsHypersurface`). Here *locally* means that for each point
`p` the zero set of some form `F` is the union of `H` and the zero set of a form `G` with
`G(p) ≠ 0`. -/
theorem isHypersurface {H} (subset : H ⊆ P.carrier)
    (equation : ∀ p ∈ P.carrier, ∃ F G k l, IsHomogeneous F k ∧ IsHomogeneous G l ∧
      eval (P.coords p) G ≠ 0 ∧
        ∀ q ∈ P.carrier, eval (P.coords q) F = 0 ↔ q ∈ H ∨ eval (P.coords q) G = 0) :
    Zariski.IsHypersurface P.IsClosed H := by
  have closed : P.IsClosed H := P.isNoetherian.isClosed_of_forall_exists subset fun p hp off => by
    -- For a point `p` off `H`, the zero set of `F` contains `H` and misses `p`.
    obtain ⟨F, G, k, l, hF, -, ne, iff⟩ := equation p hp
    exact ⟨P.zeroSet {F}, isClosed_zeroSet, by grind [mem_zeroSet_singleton hF]⟩
  refine ⟨closed, fun {W Y} (hW : P.IsSubvariety W) hY => ?_⟩
  obtain ⟨p, hp⟩ := hY.isSubvariety.nonempty
  obtain ⟨F, G, k, l, hF, hG, ne, iff⟩ := equation p (subset (hY.subset hp).2)
  -- As `G` is not zero at the point `p` of `Y`, this is also a component of the section by `F`.
  have union : W ∩ P.zeroSet {F} = W ∩ H ∪ W ∩ P.zeroSet {G} := by
    grind [mem_zeroSet_singleton hF, mem_zeroSet_singleton hG]
  have component : P.IsComponent Y (W ∩ P.zeroSet {F}) := by
    rw [union]
    exact hY.union (hW.isClosed.inter closed) (hW.isClosed.inter isClosed_zeroSet)
      fun le => ne ((mem_zeroSet_singleton hG).1 (le hp).2).2
  linarith [hW.pointDim_le_add_one hF component, hW.dim_add_one,
    IsSubvariety.dim_add_one hY.isSubvariety]

/-- The dimension of a subvariety is less than the number of homogeneous coordinates. -/
theorem IsSubvariety.dim_lt_card (hW : P.IsSubvariety W) : P.dim W < Fintype.card P.κ :=
  hW.dim_add_one.trans_le (pointDim_le_fintypeCard _)

/-! ### Orbits

A group `Γ` preserves `X`, and two points of `X` have the same image in projective space exactly
when they lie in one orbit of `Γ`. -/

variable {G : Type} [Group G] [MulAction G A] {Γ : Subgroup G}
  (mapsTo : ∀ γ ∈ Γ, MapsTo (γ • ·) P.carrier P.carrier)
  (iff : ∀ p ∈ P.carrier, ∀ q ∈ P.carrier,
    Proportional (P.coords p) (P.coords q) ↔ ∃ γ ∈ Γ, q = γ • p)
  (subset : V ⊆ P.carrier)
include mapsTo iff subset

/-- A subset `V` of `X` and its orbit `Γ V` have the same cone. -/
theorem cone_orbit : P.cone (Zariski.orbit Γ V) = P.cone V := by
  apply subset_antisymm
  · rintro x ⟨_, ⟨γ, hγ, p, hp, rfl⟩, above⟩
    have same := (iff p (subset hp) _ (mapsTo γ hγ (subset hp))).2 ⟨γ, hγ, rfl⟩
    exact ⟨p, hp, same.trans above⟩
  · exact coneOver_mono Zariski.subset_orbit

/-- Let the cone over `V ⊆ X` be the image of a connected open set of dimension `d + 1` under an
analytic immersion, and Zariski closed in the cone over `X`. If any `d + 2` linear forms satisfy on
this cone a nonzero polynomial relation, of degree at most some `D`, then the orbit `Γ V` is a
subvariety of dimension `d`. -/
theorem isSubvariety_orbit {d D : ℕ}
    (closed : ∀ x ∈ zeroLocus ℂ (P.ideal V), x ∈ P.cone P.carrier → x ∈ P.cone V)
    (immersed : (P.cone V).IsImmersed (d + 1))
    (related : (P.ideal V).ProjectsToDegree (d + 1) D) :
    P.IsSubvariety (Zariski.orbit Γ V) ∧ P.dim (Zariski.orbit Γ V) = d := by
  set W := Zariski.orbit Γ V
  have cone_eq : P.cone W = P.cone V := cone_orbit mapsTo iff subset
  rw [ideal, ← cone_eq] at related
  rw [← cone_eq] at immersed
  -- A point with the equations of `W` has the image of a point of `V`, so is a translate of it.
  have isClosed : P.IsClosed W := by
    refine isClosed_of_forall ?_ fun p hp zero => ?_
    · rintro _ ⟨γ, hγ, p, hp, rfl⟩
      exact mapsTo γ hγ (subset hp)
    rw [ideal, cone_eq] at zero
    obtain ⟨q, hq, same⟩ := closed _ zero ⟨p, hp, .rfl⟩
    obtain ⟨γ, hγ, eq⟩ := (iff q (subset hq) p hp).1 same
    exact ⟨γ, hγ, q, hq, eq.symm⟩
  have subvariety : P.IsSubvariety W :=
    isSubvariety_iff.2 ⟨isClosed, immersed.isPrime_vanishingIdeal⟩
  -- Any `d + 2` coordinates are related, and the cone has dimension at least `d + 1`.
  have upper : P.dim W < d + 1 := subvariety.coords_dependent_iff_dim_lt.1 fun j =>
    (related.exists_rename_mem j (by simp)).imp fun _ => .imp_right And.right
  have lower : d + 1 ≤ P.dim W + 1 :=
    (immersed.le_pointDim subvariety.ker_coneGenericPoint.le).trans subvariety.dim_add_one.ge
  exact ⟨subvariety, by omega⟩

end QuasiProjectiveModel

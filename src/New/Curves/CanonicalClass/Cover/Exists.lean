import Lib.Curve.Determined.Moduli
import New.Curves.CanonicalClass.Cover.Basic
import Lib.Elimination.Specialization.SmallPartner

/-!
# Every curve is a cover of the line described by its moduli

This file gives the presentation of a curve from which `CanonicalClass.Main` and
`New.Curves.Shafarevich` start. It uses numbers that depend on no choice of a model, since these
have a height bounded by the bad primes and the discriminant (`NumberField.KappaBound`). Let `k` be
algebraically closed of characteristic zero, in use the algebraic closure of a number field `F`, and
`K / k` a function field of genus at least two that comes from some `K₀ / F`. *Small* means given by
integer polynomials of bounded size, a term of the scale `𝒮` (glossary in `Cover.Defs`). A
*modulus* (`moduliOfSize`) satisfies a small equation over the coefficients of all plane projections
of the tricanonical curve, as `j` does over the coefficients of every Weierstrass equation.

Main result (`exists_branchedCover`): given the moduli that `Curve.exists_hasModuli` provides, `K`
is a cover of the line (`BranchedCover`) by some `x ∈ K₀`, with a plane equation and bases of forms
that are small in `x`, `y` and moduli `b i`. Branch values are invariants of the curve only for a
special `x`. On `Y² = X³ + A X + B` with `A B ≠ 0` the function `x = 2 A X / (3 B)` does not change
under scaling; it has `y² = x³ + 3 a x + 2 a` with `a = j / (1728 - j)`, so its branch values are
small roots over `j`. Likewise take an `x` whose value at any of many general points is small over
their cross ratios, which depend on no basis. It has a plane equation that is small over small
roots over a few moduli in `F` (`IsConstantExtension.exists_isPlaneModel_moduli`), and the branch
values and the constants of some bases are small roots over these moduli too. For the `b i` take all
small roots of one size: these are finitely many, and the Galois group permutes them.
-/

open IntermediateField Module MvPolynomial Set Curve Size FunctionField

namespace CanonicalClass

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [IsAlgClosed k]
  [IsFunctionField k K] {s : ℕ}

section Partners

/-! ### Branch values and bases over the constants of a plane model

*Size* bounds the degree and the logarithmic height of an integer polynomial. Let the plane equation
of `x` and `y` have size `𝒮 s` over a set `S` of at most `𝒮 (s + 6)` constants. Pairing each member
of `S` with itself makes the curve a pair with itself (`diagonal`). The *small roots* are those of
size `𝒮 (s + 1082)` over `S`; they suffice to write the branch values and some bases of forms. -/

variable {S : Set k} {x y : K} (few_S : S.ncard ≤ 𝒮 (s + 6))
  (diagonal : IsPlaneModelPair (graphOn id S) s s (x, y) (x, y)) (finite_S : S.Finite)
include few_S diagonal finite_S

omit [CharZero k] [IsFunctionField k K] in
/-- Any few numbers `c` have partners `w` among the small roots over `S`, over which the curve stays
its own copy. For a small system of equations and inequations over `S` that has a solution has one
among these roots. -/
theorem exists_isPlaneModelPair_smallPolyRoots {ι : Type} [Fintype ι] (c : ι → k)
    (few : Fintype.card ι ≤ 𝒮 (s + 35)) : ∃ w, range w ⊆ smallPolyRoots (𝒮 (s + 1082)) S ∧
      IsPlaneModelPair (graphOn id S ∪ pairs c w) s (s + 1040) (x, y) (x, y) :=
  have ⟨w, small, alike, _⟩ :=
    exists_preservesIntegrality_smallPolyRoots ⊤ (s := s + 1040) absorbs_id finite_S (by small) c
  ⟨w, small, diagonal.mono subset_union_left alike⟩

/-- Let `K = k(x, y)`, with a plane equation of size `𝒮 s` over a set `S` of at most `𝒮 (s + 6)`
constants (`diagonal`, `few_S`). Then distinct constants `b i` that include all roots of size
`𝒮 (s + 1082)` over `S` (`smallPolyRoots`) include the finite branch values of `x`, that is, they
are a branch set (`IsBranchSet`). The level `s + 1082` comes from
`exists_isPlaneModelPair_smallPolyRoots` and is not sharp. -/
theorem isBranchSet_of_smallPolyRoots_subset {ι : Type} {b : ι → k} (injective : b.Injective)
    (all : smallPolyRoots (𝒮 (s + 1082)) S ⊆ range b) : IsBranchSet x b := by
  -- There are few branch values `β`, and their partners `w` again include the branch values.
  have hx : Transcendental k x := diagonal.transcendental.1
  obtain ⟨l, β, branch, l_le, -⟩ := exists_isBranchSet hx
  have zeros_le : (divForm (diff k x))⁺.deg ≤ 𝒮 (s + 3) := diagonal.deg_posPart_divForm_le
  have few_β : l + 2 ≤ 𝒮 (s + 35) := (by grind : l + 2 ≤ 𝒮 (s + 3) + 2).trans (by small)
  obtain ⟨w, small, pair⟩ :=
    exists_isPlaneModelPair_smallPolyRoots few_S diagonal finite_S β (by simpa)
  have branch' : IsBranchSet x w := pair.isBranchSet (.inr ⟨·, rfl⟩) branch
  refine ⟨hx, injective, fun finite off ↦ branch'.ordForm_diff_eq_zero finite fun j ↦ ?_⟩
  obtain ⟨i, eq : b i = w j⟩ := all (small (mem_range_self j))
  exact eq ▸ off i

/-- Let `K = k(x, y)`, with a plane equation of size `𝒮 s` over a set `S` of at most `𝒮 (s + 6)`
constants (`diagonal`, `few_S`). For `n ≤ 2` the regular `n`-canonical forms have a basis
`φ a (dx)ⁿ` where each `φ a` is a quotient of integer polynomials of size `𝒮 (s + 30)` in `x`, `y`
and the roots of size `𝒮 (s + 1082)` over `S` (`smallPolyRoots`). The numerals count steps of
elimination and are not sharp. -/
theorem exists_basis_mem_smallFractions_smallPolyRoots {n : ℕ} (hn : n ≤ 2) :
    ∃ (r : ℕ) (φ : Fin r → K), IsPluricanonicalBasis k x n φ ∧ ∀ a,
      φ a ∈ smallFractions (𝒮 (s + 30))
        (planeGenerators (smallPolyRoots (𝒮 (s + 1082)) S) x y) := by
  -- The members of a basis `e` are small quotients over a small set `Z` of constants.
  obtain ⟨r, e, basis⟩ := exists_isPluricanonicalBasis k x n
  obtain ⟨Z, few_Z : Z.card ≤ 𝒮 (s + 20),
      over_Z : ∀ a, e a ∈ smallFractions (𝒮 (s + 15)) (planeGenerators (Z : Set k) x y)⟩ :=
    diagonal.exists_forall_basis_mem_smallFractions (hn.trans (𝒮.two_le s)) basis
  -- The same quotients in the partners `w` of `Z` give a basis `φ`.
  obtain ⟨w, small, pair⟩ := exists_isPlaneModelPair_smallPolyRoots few_S diagonal finite_S
    ((↑) : Z → k) (by simpa using by small)
  set A := graphOn id S ∪ pairs ((↑) : Z → k) w
  obtain ⟨φ, basis', same : ∀ a, SameFunction A (x, y) (x, y) (s + 30) (e a) (φ a)⟩ :=
    pair.exists_isPluricanonicalBasis (u := s + 30) (by small [hn]) (by simp [A, image_union])
      over_Z basis
  have partners : Prod.snd '' A ⊆ smallPolyRoots (𝒮 (s + 1082)) S := by
    simpa [A, image_image, image_union] using ⟨fun _ ↦ mem_smallPolyRoots_of_mem, small⟩
  exact ⟨r, φ, basis', fun a ↦ smallFractions_mono le_rfl
    (union_subset_union_left _ (image_mono partners)) (pair.mem_smallFractions (same a)).2⟩

end Partners

/-- **A plane model of bounded size has branch values and bases of bounded size**: they are
algebraic over the constants of the plane equation, by equations of bounded size. Here *size* bounds
the degree and the logarithmic height of an integer polynomial. Precisely, let `T` be a set of at
most `𝒮.dim s` constants (the bound of the scale for numbers of variables), let the equation of `x`
and `y` have size `𝒮 s` over the set `S` of the roots of that size over `T` (`smallPolyRoots`), and
let `B` be the set of all roots of size `𝒮 (s + 1100)` over `T`. Then `B` has at most `𝒮 (s + 4300)`
members and contains the finite branch values of `x`, and in the weights `n = 1, 2` the regular
forms have a basis `φ (dx)ⁿ` whose coefficients `φ` are fractions of size `𝒮 (s + 4300)` in members
of `B` and the coordinates of a plane model with the same `x` (the statement does not keep `y`). The
conclusion collects these in a `BranchedCover` whose numbers `b i` are all the members of `B`. The
numerals are not sharp. -/
theorem exists_branchedCover_isSmall (hg : 2 ≤ genus k K) {T : Set k} (finite_T : T.Finite)
    (few_T : T.ncard ≤ 𝒮.dim s) {x y : K} {E : MvPolynomial (Fin 2) k} (model : IsPlaneModel E x y)
    (hE : E ∈ smallPolysOver (𝒮 s) (smallPolyRoots (𝒮 s) T) (Fin 2)) :
    ∃ (N : ℕ) (C : BranchedCover k K N (genus k K)),
      C.IsSmall (s + 4300) ∧ C.x = x ∧ range C.b = smallPolyRoots (𝒮 (s + 1100)) T := by
  -- The curve is its own copy over the small set `S`, and `B` holds the small roots over `S`.
  set S := smallPolyRoots (𝒮 s) T
  set B := smallPolyRoots (𝒮 (s + 1100)) T
  obtain ⟨finite_S, few_S : S.ncard ≤ 𝒮 (s + 6)⟩ :=
    ncard_le_of_subset_smallPolyRoots absorbs_id finite_T few_T subset_rfl
  have diagonal : IsPlaneModelPair (graphOn id S) s s (x, y) (x, y) :=
    model.isPlaneModelPair_self hE finite_S
  have S_subset : S ⊆ B := smallPolyRoots_mono (by small) subset_rfl
  have roots_subset : smallPolyRoots (𝒮 (s + 1082)) S ⊆ B :=
    fun _ mem ↦ mem_smallPolyRoots_of_subset_smallPolyRoots absorbs_id mem subset_rfl
  -- There are few roots of bounded size over few constants. Number them; zero and one are two.
  obtain ⟨finite_B : B.Finite, few_B : B.ncard ≤ 𝒮 (s + 1106)⟩ :=
    ncard_le_of_subset_smallPolyRoots (s := s + 1100) absorbs_id finite_T (by small) subset_rfl
  obtain ⟨m, b, injective, range_b : range b = B⟩ := finite_B.fin_param
  have card_B : B.ncard = m := by simp [← range_b, ncard_range_of_injective injective]
  have two : 2 ≤ B.ncard :=
    (one_lt_ncard finite_B).2 ⟨0, zero_mem_smallPolyRoots, 1, one_mem_smallPolyRoots, zero_ne_one⟩
  obtain ⟨N, rfl⟩ : ∃ N, m = N + 2 := Nat.exists_eq_add_of_le' (two.trans_eq card_B)
  rw [← range_b] at S_subset roots_subset
  let C : BranchedCover k K N (genus k K) :=
    { x, y, b, two_le := hg, genus_eq := rfl, adjoin_eq_top := model.adjoin_eq_top
      isBranchSet :=
        isBranchSet_of_smallPolyRoots_subset few_S diagonal finite_S injective roots_subset }
  have small : C.IsSmall (s + 4300) :=
    { card_branch := card_B.ge.trans (by small)
      model := ⟨E, smallPolysOver_mono (by small) S_subset hE, model⟩
      exists_basis n hn := by
        obtain ⟨r, φ, basis, mem⟩ :=
          exists_basis_mem_smallFractions_smallPolyRoots few_S diagonal finite_S hn.2
        exact ⟨r, φ, basis, fun a ↦ smallFractions_mono (by small)
          (union_subset_union_left _ (image_mono roots_subset)) (mem a)⟩ }
  exact ⟨N, C, small, rfl, range_b⟩

/-- **Existence of small covers.** A number is *small over* a set if it is a root of an integer
polynomial of bounded size in the members of the set (glossary of `Cover.Defs`). Let `K₀ / F` have
genus `g ≥ 2` and the constant extension `K / k`. The hypothesis `hτ` (`HasModuli`) is what
`Curve.exists_hasModuli` provides. In it `ξ` is the generic point of the tricanonical curve, small
over a function `t` and constants `A`. The constants `τ` and the values of `t` at many general
points are small over the cross ratios of these points, and conversely. Then `K` is a cover `x` of
the line, branched only over numbers `b i` and infinity, with four properties; the proof takes
`x = t`. The numerals are not sharp.
* It is defined over `F`: the map `x` lies in `K₀`, and `Gal(k/F)` permutes the `b i`.
* Its plane equation and its bases of forms are given by integer polynomials of size `𝒮 (s + 5000)`
  in the coordinates and the `b i`. So the `b i` are the only constants, which is why there are far
  more of them than branch values.
* The `b i` are moduli of that size, like the `j`-invariant: they are small over the coefficients of
  the tricanonical curve in every basis (`moduliOfSize`).
* Among them are the members of `τ`. -/
theorem exists_branchedCover {F K₀ : Type} [Field F] [CharZero F] [Field K₀] [Algebra F K₀]
    [IsFunctionField F K₀] [IsIntegrallyClosedIn F K₀] [Algebra F k] [Algebra K₀ K]
    {g : ℕ} (hg : 2 ≤ g) (genus_eq : genus F K₀ = g)
    (h : IsConstantExtension F K₀ k K) {t : K₀} {r : ℕ} {ξ : Fin r → K₀}
    {A : Finset F} {τ : Set F}
    (hτ : Shafarevich.HasModuli 𝒮 (s + 515) 3 A ξ τ fun _ : Fin 1 ↦ t) :
    ∃ (N : ℕ) (C : BranchedCover k K N g),
      C.IsDefinedOver F K₀ ∧ C.IsSmall (s + 5000) ∧
        range C.b ⊆ moduliOfSize k C.x (𝒮 (s + 5000)) ∧ algebraMap F k '' τ ⊆ range C.b := by
  -- The genus of `K / k` is `g`. The curve has a plane model that is small over small roots over
  -- the image `T` of `τ`. The numbers of the cover are all such roots of a larger size.
  obtain rfl : genus k K = g := h.genus_eq.trans genus_eq
  obtain ⟨y, E, model : IsPlaneModel E (algebraMap K₀ K t) y, hE⟩ :=
    h.exists_isPlaneModel_moduli hτ
  set T := algebraMap F k '' τ
  obtain ⟨finite, few : τ.ncard ≤ 𝒮 (s + 522)⟩ := hτ.finite_and_ncard_le absorbs_id
  obtain ⟨N, C, small : C.IsSmall (s + 5000), x_eq : C.x = algebraMap K₀ K t,
      range_eq : range C.b = smallPolyRoots (𝒮 (s + 1800)) T⟩ :=
    exists_branchedCover_isSmall hg (finite.image _) (by small [absorbs_id]) model hE
  -- The Galois group fixes `T`, so it keeps the small roots over `T`.
  have stable (γ : Gal(k/F)) (i) : γ (C.b i) ∈ range C.b := by
    have fixed : γ.toRingHom '' T ⊆ T := by simp [T, image_image]
    exact range_eq.ge (smallPolyRoots_mono le_rfl fixed
      ((map_mem_smallPolyRoots_iff γ.injective).2 (range_eq.le ⟨i, rfl⟩)))
  refine ⟨N, C, ⟨h, ⟨t, x_eq.symm⟩, stable⟩, small, ?_,
    fun _ ha ↦ range_eq.ge (mem_smallPolyRoots_of_mem ha)⟩
  -- Small roots over moduli are moduli.
  rw [range_eq, x_eq]
  intro a ha S projection
  have T_subset : T ⊆ smallPolyRoots (𝒮 (s + 605)) S :=
    fun _ hc ↦ h.image_subset_moduliOfSize hτ hc projection
  exact mem_smallPolyRoots_of_subset_smallPolyRoots absorbs_id ha T_subset

end CanonicalClass

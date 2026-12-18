import Lib.MixedDomain.Reduction.WeaklySpecial
import New.Mixed.ThetaModel.CentralQuotient
import Lib.Hermitian.Slice.SpecialPoint

/-!
# Descents: contracting a weakly special subvariety by a special correspondence

In the pure case Zilber–Pink rests on large Galois orbits. On a mixed Shimura variety these fail:
for coprime `i, j > 0` the rational point `(2 ^ i, 2 ^ j)` of `𝔾ₘ²` has the special closure
`x ^ j = y ^ i`, of large degree. This folder supplies the substitute, an induction that lowers the
dimension `d p` of the special closure of a point `p`. A *descent* (`IsDescent`) is a
correspondence from `p` to a point `q` along which bounds for `q` give bounds for `p`. It is
special, and the definition bounds the dimensions of its two fibres; in use it has bounded
complexity, and in the induction it lowers `d`. This file
constructs descents; `New.Mixed.Descent.Arithmetic`, to be read next, has the main theorems, which
carry degree, height and complexity along them.

Main result (`Hom.isDescent_projectionGraph`): let `S` be a weakly special subdomain through `p`,
inside the special closure of `p`, and the preimage of one, `S'`, under a morphism `φ`. Apply `φ`
and project along `S'` to a special subdomain that meets it once. This is a descent from `p`, and
`d` drops by at least `dim S`. A small transversal exists if the datum has bounded size and `S'` has
bounded complexity and no toric directions (`exists_slice_inter_specialSubdomain_eq`), so `φ` is
chosen to divide by those of `S`. Likewise a reduced point on a small torsion coset whose direction
lies in its Mumford–Tate algebra descends to the zero section
(`IsAbelianSubspace.exists_isDescent`).

## Glossary

* *mixed datum* (`PolarizedMixedDatum`): a mixed Shimura datum in integral coordinates. Its Lie
  algebra is `P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W` (grading element, pure, abelian and toric part) and its domain is
  `X × V_ℝ × W_ℂ`, with `X` hermitian symmetric. A point `p = (y, v, s)` has a Hodge cocharacter
  `μ p ∈ P_ℂ`. A morphism `φ` (`Hom`) acts on points, and on Lie algebras by `φ.lie`.
* *special subdomain* `X_U` (`specialSubdomain`): the points `p` with `μ p ∈ U_ℂ`, for a rational
  subalgebra `U`. The least one through `p` is that of the Mumford–Tate algebra
  (`mumfordTateAlgebra`); its orbit is the *special closure* of `p`, of dimension `d p`
  (`specialDim`).
* *slice* (`slice U p`): the points `q` with `μ q - μ p ∈ U_ℂ`. If `μ p` normalises `U_ℂ`, it is a
  weakly special subdomain of dimension `sliceDim U`; for `U ⊆ W` it covers a coset of a subtorus.
  `IsSliceInClosure U p` says that it is weakly special and lies in the least special subdomain.
* *fibre dimension* (`φ.fibreDim U`): that of the fibres of a morphism `φ` on `X_U`.
* *complexity*: a bound for the entries of integral vectors that span a subalgebra
  (`SpanSizeLE`), and so a measure of its special subvariety (`IsSpecialOfComplexityLE`).
* *size* of a datum (`SizeLE`): a bound for its ranks, its structure constants and the norm of the
  base point of `X`.
* *reduced* (`reducedSet b`): `y` lies in a Siegel set of `X` with constant `b`, and `v` and `Re s`
  are at most `b`.
* *growth scale* (`GrowthScale`): two increasing sequences of bounds `σ.dim s ≤ σ s`, with
  `σ s ^ σ.dim s ≤ σ (s + 1)`; `σ.dim s` bounds ranks and exponents and is not a dimension. The
  *level* `s` is unrelated to the toric coordinate. *Small* means at most `σ (s + c)` for a constant
  `c`; these offsets add up the costs of the lemmas used and are not sharp.
* `M♯` (`centralQuotientTarget`): a second datum, depending only on `M`, such that each rational
  subspace of `W` is the kernel of a morphism `M → M♯`. So one target receives all quotients of `M`
  by subtori of its toric fibres.
-/

open Cocharacter Matrix Set
noncomputable section

namespace PolarizedMixedDatum

variable {n n' : ℕ} {α α' β β' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β'] {M : PolarizedMixedDatum n α β}
  {M' : PolarizedMixedDatum n' α' β'} {N : LieSubalgebra ℚ (M.LieAlg ℚ)} {p : M.Point}
  {q : M'.Point} {R : LieSubalgebra ℚ ((M.prod M').LieAlg ℚ)} {σ : GrowthScale} {s : ℕ}

/-! ### Pull-back along a correspondence

Pull-back carries a special subvariety through `q` back to one through `p` when a special
correspondence joins the two points. It also serves to compare the dimensions of their special
closures. -/

/-- The pull-back of `N` along the correspondence `R`, a subalgebra of the product: the elements `a`
with `(a, b) ∈ R` for some `b ∈ N`. If `R` is the graph of a homomorphism, this is the preimage of
`N`. -/
def pullback (R : LieSubalgebra ℚ ((M.prod M').LieAlg ℚ)) (N : LieSubalgebra ℚ (M'.LieAlg ℚ)) :
    LieSubalgebra ℚ (M.LieAlg ℚ) :=
  (R ⊓ N.comap (Hom.snd M M').lie).map (Hom.fst M M').lie

/-- Let the product datum have size at most `σ.dim s`. If `R` and `N` are spanned by integral
vectors with entries at most `σ s`, then the pull-back of `N` along `R` is spanned by integral
vectors with entries at most `σ (s + 20)`. -/
theorem _root_.Submodule.SpanSizeLE.pullback {N} (size : (M.prod M').SizeLE (σ.dim s))
    (small : R.SpanSizeLE (σ s)) (small' : N.SpanSizeLE (σ s)) :
    (pullback R N).SpanSizeLE (σ (s + 20)) := by
  -- Both projections have matrices with entries at most `1`.
  have card : Fintype.card (M.prod M').Index ≤ σ.dim (s + 2) := size.card_index_le
  have card' : Fintype.card M'.Index ≤ σ.dim (s + 2) := le_trans (by simp; omega) card
  have preimage : (N.comap (Hom.snd M M').lie).SpanSizeLE (σ (s + 10)) :=
    (small'.mono (by small)).comap card card' Hom.sizeLE_snd
  exact Hom.sizeLE_fst.spanSizeLE_map (size.mono (by small)) <|
    (small.mono (by small)).inf preimage (by small)

/-- If `(p, q)` lies on the special subdomain of `R` and `q` on that of `N`, then `p` lies on the
special subdomain of the pull-back of `N` along `R`. -/
theorem mem_specialSubdomain_pullback {N} (mem : p.pair q ∈ specialSubdomain R)
    (hq : q ∈ specialSubdomain N) : p ∈ specialSubdomain (pullback R N) := by
  have mem_inf : p.pair q ∈ specialSubdomain (R ⊓ N.comap (Hom.snd M M').lie) := by
    simpa [specialSubdomain_inf, Hom.specialSubdomain_comap, mem, hq] using mem.1
  simpa using! (Hom.fst M M').mapsTo_specialSubdomain mem_inf

/-! ### Descents -/

/-- A *descent* from `p` to `q` is a special subdomain `X_R` of the product through `(p, q)` whose
fibre over `p` is a point and whose fibre over `q` has dimension at most `d p - d q`, where `d` is
the dimension of the special closure of a point (Galois descent is not meant). It imitates the graph
of a morphism of mixed Shimura varieties that takes `p` to `q` and contracts only directions inside
the special closure of `p`. So a special subvariety `S ∋ q` pulls back to one, `S' ∋ p`, with
`dim S' - d p ≤ dim S - d q` (`IsDescent.sliceDim_pullback_add_le`).

For coprime `i, j > 0` the graph of `φ (x, y) = x ^ j / y ^ i` on `𝔾ₘ²` is a descent from
`p = (2 ^ i, 2 ^ j)` to `q = 1`: the fibres of `φ` are curves, and `d p - d q = 1`. The graph of
`(x, y) ↦ x` is not a descent from this point, as its fibres are curves while `d p - d q = 0`.
Likewise `(x, y) ↦ x - y` on the fibre square of a universal elliptic curve is a descent from each
point `(x, x)` with `x` not torsion. If both fibres are points, `d` need not drop, so `q` may be a
copy of `p`. -/
structure IsDescent (R : LieSubalgebra ℚ ((M.prod M').LieAlg ℚ)) (p : M.Point) (q : M'.Point) :
    Prop where
  /-- The correspondence relates `p` to `q`. -/
  mem : p.pair q ∈ specialSubdomain R
  /-- The fibre over `p` is a point. -/
  graph : (Hom.fst M M').fibreDim R = 0
  /-- The fibre over `q` has dimension at most `d p - d q`. -/
  drop : (Hom.snd M M').fibreDim R + specialDim q ≤ specialDim p

namespace IsDescent

variable (descent : IsDescent R p q) {N : LieSubalgebra ℚ (M'.LieAlg ℚ)}
include descent

theorem mem_domain : p ∈ M.domain ∧ q ∈ M'.domain :=
  pair_mem_domain_iff.1 descent.mem.1

/-- Let `X_R` be a descent from `p` to `q`. If `q` normalises `N`, then `(p, q)` normalises the part
of `R` over `N`. -/
theorem isNormalizedBy_inf_comap (hN : IsNormalizedBy N q) :
    IsNormalizedBy (R ⊓ N.comap (Hom.snd M M').lie) (p.pair q) :=
  (isNormalizedBy_of_mem_specialSubdomain descent.mem).inf (.comap (by simpa) descent.mem.1)

/-- **Dimension of a pull-back.** Let `X_R` be a descent from `p` to `q`, let `q` normalise `N`, and
let `N'` be the pull-back of `N` along `R`. The weakly special subdomains (slices) `S'` of `N'`
through `p` and `S` of `N` through `q` have `dim S' - d p ≤ dim S - d q`. -/
theorem sliceDim_pullback_add_le (hN : IsNormalizedBy N q) :
    sliceDim (pullback R N) + specialDim q ≤ specialDim p + sliceDim N := by
  -- The pull-back is the first projection of the part `G` of the graph over `N`.
  let ψ := Hom.snd M M'
  let G := R ⊓ N.comap ψ.lie
  have hG : IsNormalizedBy G (p.pair q) := descent.isNormalizedBy_inf_comap hN
  -- By rank and nullity `G` is no smaller than this image, and `ψ` maps it into `N`.
  have le := calc sliceDim (pullback R N)
    _ ≤ sliceDim G := le_self_add.trans_eq (hG.sliceDim_map_add_fibreDim (.fst M M'))
    _ ≤ sliceDim N + ψ.fibreDim R :=
      hG.sliceDim_le_add ψ inf_le_left (LieSubalgebra.map_le_iff_le_comap.2 inf_le_right)
  linarith [descent.drop]

/-- **Pull-back inside the special closure.** Let `X_R` be a descent from `p` to `q`. Let the
slice of `N` through `q` be a weakly special subdomain inside the least special one
(`IsSliceInClosure`). Then so is the slice through `p` of the pull-back of `N` along `R`, and its
codimension is no larger. -/
theorem isSliceInClosure_pullback (inside : IsSliceInClosure N q) :
    IsSliceInClosure (pullback R N) p ∧
      specialDim p + sliceDim N ≤ specialDim q + sliceDim (pullback R N) := by
  let N' := pullback R N
  have hN' : IsNormalizedBy N' p := by
    simpa using! (descent.isNormalizedBy_inf_comap inside.isNormalizedBy).map (Hom.fst M M')
  -- Along any special correspondence, pull-back does not raise the codimension in the least
  -- subdomain. So the part of the slice of `N'` in it already has the largest possible dimension.
  have lower : specialDim p + sliceDim N ≤ specialDim q + sliceDim (mumfordTateAlgebra p ⊓ N') := by
    simpa using! (Hom.fst M M').specialDim_add_sliceDim_le (.snd M M') descent.mem (N := N)
      (inside := by simpa)
  have upper : sliceDim N' + specialDim q ≤ specialDim p + sliceDim N :=
    descent.sliceDim_pullback_add_le inside.isNormalizedBy
  refine ⟨⟨hN', ?_⟩, by grw [lower, sliceDim_mono inf_le_right]⟩
  rw [hN'.slice_subset_specialSubdomain_iff (mem_specialSubdomain_mumfordTateAlgebra hN'.mem)]
  omega

end IsDescent

/-! ### Projection along slices to a transversal

A slice `S` is contracted in two steps. A morphism `φ` divides by the toric directions of `S`. The
other directions need not be an ideal, so one cannot divide by them. Instead one projects along the
slices of the image to a special subdomain `X_C` that meets the slice through `φ p` once
(`Hom.projectionGraph`). On a product `A × B` of abelian varieties the slices of the Lie algebra of
`A` are the `A × {b}`, the subvariety `{0} × B` meets each once, and the map is `(a, b) ↦ (0, b)`.
-/

namespace Hom

variable (φ : M.Hom M') {N' C : LieSubalgebra ℚ (M'.LieAlg ℚ)}

/-- **Descent to a transversal.** The *slice* of a subalgebra through a point is the subdomain in
its direction. Let the Hodge cocharacter of `φ p` normalise `N'`, so that the slice of `N'` through
`φ p` is weakly special. Let the special subdomain of `C` meet this slice in the one point `q`, and
let the slice `S` of `φ⁻¹ N'` through `p` lie in the least special subdomain through `p`
(`IsSliceInClosure`). Apply `φ` and then project along the slices of `N'` to the subdomain of `C`.
The graph of this map is a descent from `p` to `q` (`IsDescent`), and the dimension of the special
closure drops by at least `dim S`. -/
theorem isDescent_projectionGraph (hN' : IsNormalizedBy N' (φ p))
    (transversal : slice N' (φ p) ∩ specialSubdomain C = {q})
    (inside : IsSliceInClosure (N'.comap φ.lie) p) :
    IsDescent (φ.projectionGraph N' C) p q ∧
      specialDim q + sliceDim (N'.comap φ.lie) ≤ specialDim p := by
  set R := φ.projectionGraph N' C
  set N := N'.comap φ.lie
  -- A point `y` over `p` lies on `X_C` and on the slice of `N'`, so it is `q`.
  obtain ⟨hq, q_mem⟩ : q ∈ slice N' (φ p) ∩ specialSubdomain C := transversal.ge rfl
  have at_q : IsNormalizedBy N' q := hN'.of_mem_slice hq
  have over_p {y} : p.pair y ∈ specialSubdomain R ↔ y = q := by
    rw [φ.pair_mem_specialSubdomain_projectionGraph_iff N' C inside.isNormalizedBy.mem hN',
      transversal, mem_singleton_iff]
  have mem : p.pair q ∈ specialSubdomain R := over_p.2 rfl
  have point : (fst M M').fibreDim R = 0 := by
    rw [fibreDim_eq_zero_iff _ mem]
    intro r related same
    obtain ⟨x, y, rfl⟩ := r.exists_eq_pair
    obtain rfl : x = p := by simpa using same
    rw [over_p.1 related]
  -- The graph carries `N` into `N' ∩ C`, whose slice through `q` is a point. So this point has at
  -- most the codimension of the slice of `N`.
  have forward : (R ⊓ N.comap (fst M M').lie).map (snd M M').lie ≤ N' ⊓ C := by
    rintro _ ⟨a, ⟨ha, in_N⟩, rfl⟩
    obtain ⟨⟨-, in_C⟩, congruent⟩ := (φ.mem_projectionGraph_iff N' C).1 ha
    exact ⟨by simpa using N'.sub_mem in_N congruent, in_C⟩
  have zero : sliceDim (N' ⊓ C) = 0 := by
    rwa [(at_q.inf (isNormalizedBy_of_mem_specialSubdomain q_mem)).sliceDim_eq_zero_iff, slice_inf,
      slice_eq_specialSubdomain q_mem, slice, slice_eq_of_mem hq]
  have contracts : specialDim q + sliceDim N ≤ specialDim p := by
    have carried : specialDim q + sliceDim N ≤ specialDim p + sliceDim (N' ⊓ C) := by
      grw [← sliceDim_mono (inf_le_right.trans forward)]
      simpa using (snd M M').specialDim_add_sliceDim_le (fst M M') mem (N := N)
        (inside := by simpa)
    omega
  -- It carries zero back into `N`. So the fibre over `q` has at most the dimension of the slice of
  -- `N`.
  have backward : (R ⊓ (snd M M').lie.ker).map (fst M M').lie ≤ N := by
    rintro _ ⟨a, ⟨ha, zero : (snd M M').lie a = 0⟩, rfl⟩
    simpa [zero] using! ((φ.mem_projectionGraph_iff N' C).1 ha).2
  have fibre : (snd M M').fibreDim R ≤ sliceDim N := by
    simpa [point] using!
      ((isNormalizedBy_of_mem_specialSubdomain mem).inf_ker _).sliceDim_le_add _
        inf_le_left backward
  exact ⟨⟨mem, point, by omega⟩, contracts⟩

end Hom

/-- **A criterion for a special subdomain to meet a weakly special one once.** Let `p = (y, v₀, s)`
normalise `N`, and let the subalgebra `C` be the sum of the line of the grading element `w` and of
subspaces `Z ⊆ 𝔢`, `A ⊆ V` and `L ⊆ W` (`graded`; the implicit `subalgebra`, `acts` and `pairs` say
that `Z` is a subalgebra, `[Z, A] ⊆ A` and `[A, A] ⊆ L`). Suppose that `y ∈ Z_ℝ` and what `Z`
shares with the part of `N` in `𝔢` commutes with `y`; that `A` meets the part of `N` in `V` in zero
and the real span of their sum contains `v₀`; and that `L` is a complement of `N ∩ W`. Then the
special subdomain of `C` meets the slice of `N` through `p` in exactly one point, of the form
`(y, v, z)` with `v ∈ A_ℝ`. -/
theorem IsNormalizedBy.exists_slice_inter_specialSubdomain_graded_eq (hN : IsNormalizedBy N p)
    {Z A L subalgebra acts pairs} (y_mem : p.y ∈ Z.realSpan)
    (pure : PolarizedMixedDatum.purePart N ⊓ Z ≤ M.pure.stabilizer p.y)
    (abelian : Disjoint (abelianPart N) A) (v_mem : p.v ∈ (abelianPart N ⊔ A).realSpan)
    (toric : IsCompl (toricPart N) L) :
    ∃ v ∈ A.realSpan, ∃ z, slice N p ∩
      specialSubdomain (graded (H := Z) (B := A) (L := L) ⊤ subalgebra acts pairs) =
        {.mk p.y v z} := by
  -- The equations of the slice for the abelian and the toric coordinate have one solution each,
  -- `v` in `A_ℝ` and then `z` in `L_ℂ`.
  obtain ⟨v, ⟨v_N, v_A⟩, v_unique⟩ : ∃! v, v - p.v ∈ (abelianPart N).realSpan ∧ v ∈ A.realSpan :=
    Submodule.existsUnique_sub_mem_piBaseChange abelian v_mem
  obtain ⟨z, ⟨z_N, z_L⟩, z_unique⟩ : ∃! z, z - (p.s + (1 / 2 : ℂ) • Complex.ofReal ∘
      M.pairing ℝ p.v v) ∈ (toricPart N).complexSpan ∧ z ∈ L.complexSpan :=
    Submodule.existsUnique_sub_mem_piBaseChange toric.disjoint (by simp [toric.sup_eq_top])
  refine ⟨v, v_A, z, eq_singleton_iff_unique_mem.2 ⟨⟨?_, ?_⟩, fun r ⟨on_slice, on_C⟩ => ?_⟩⟩
  · exact hN.mem_slice_iff.2 ⟨HermitianDatum.self_mem_slice hN.mem, v_N, by rwa [sub_sub]⟩
  · exact mem_specialSubdomain_graded_iff.2 ⟨hN.mem, y_mem, v_A, z_L⟩
  -- A point `r` of the intersection has the same coordinates, one after the other.
  obtain ⟨y_N, v_N, s_N⟩ := hN.mem_slice_iff.1 on_slice
  obtain ⟨-, y_C, v_C, s_C⟩ := mem_specialSubdomain_graded_iff.1 on_C
  have y_eq : r.y = p.y := HermitianDatum.eq_of_mem_slice_of_le_stabilizer hN.mem pure
    ⟨y_N.1, Submodule.piBaseChange_inf.ge ⟨y_N.2, sub_mem y_C y_mem⟩⟩
  have v_eq : r.v = v := v_unique _ ⟨v_N, v_C⟩
  rw [v_eq, sub_sub] at s_N
  exact Point.ext y_eq v_eq (z_unique _ ⟨s_N, s_C⟩)

/-- **A special transversal of bounded complexity.** A weakly special subdomain is met in exactly
one point by a small special subdomain. Let the Hodge cocharacter of `p` normalise the rational
subalgebra `N`, spanned by integral vectors with entries at most `σ s`, and let `N ∩ W = 0`. Let
`σ.dim s` bound the size of `M` (`SizeLE`). Then some `C`, spanned by integral vectors
with entries at most `σ (s + 116)`, has `X_C` meeting the weakly special subdomain `slice N p` in
one point. -/
theorem IsNormalizedBy.exists_slice_inter_specialSubdomain_eq (size : M.SizeLE (σ.dim s))
    (hN : IsNormalizedBy N p) (small : N.SpanSizeLE (σ s))
    (toric : toricPart N = ⊥) :
    ∃ C x, C.SpanSizeLE (σ (s + 116)) ∧ slice N p ∩ specialSubdomain C = {x} := by
  -- A small maximal torus `T` of the pure part of `N` fixes a point of the pure slice. Replace `p`
  -- by a point of the slice over that point.
  obtain ⟨y, hy, -, T, torus : M.pure.IsTorusAt T y, maximal, T_small⟩ :=
    hN.purePart.exists_isTorusAt (size.pure.mono (by small)).sizeIn (small.purePart size)
  obtain ⟨p, hp, rfl⟩ := hN.surjOn_y_slice hy
  replace hN : IsNormalizedBy N p := hN.of_mem_slice hp
  rw [slice, ← slice_eq_of_mem hp]
  -- The abelian part of `N` has a small complement `A` that defines an abelian subvariety.
  obtain ⟨A, A_small, isCompl : IsCompl (abelianPart N) A, A_stable : M.IsAbelianSubspace p.y A⟩ :=
    hN.isAbelianSubspace_abelianPart.exists_spanSizeLE_isCompl
      (size.mono (by small)) (small.abelianPart size)
  -- The parts of the transversal `C` are the stabiliser `Z` of `A` in the centraliser of `T`, the
  -- complement `A` and the whole torus.
  obtain ⟨Z, Z_le, Z_small, Z_subalgebra, mem_Z, preserves⟩ :
      ∃ Z ≤ T.centralizer, Z.SpanSizeLE (σ (s + 116)) ∧ Submodule.IsSubalgebra Z ∧
        p.y ∈ Z.realSpan ∧ ∀ z ∈ Z, ∀ v ∈ A, M.rep ℚ z *ᵥ v ∈ A :=
    A_stable.exists_stabilizing_subalgebra_mem_realSpan (size.mono (by small))
      (A_small.mono (by small)) Submodule.isSubalgebra_centralizer
      (HermitianDatum.le_stabilizer_iff.1 torus.le_stabilizer)
      (LieLattice.spanSizeLE_centralizer (size.pure.toSizeLE.mono (by small)) T_small)
  let C := graded (H := Z) (B := A) (L := ⊤) ⊤ Z_subalgebra preserves (by simp)
  have C_small : C.SpanSizeLE (σ (s + 116)) :=
    spanSizeLE_graded Z_small (A_small.mono (by small)) Submodule.spanSizeLE_top
  -- What commutes with `T` in the pure part of `N` lies in `T`, so fixes `p.y`.
  have pure : PolarizedMixedDatum.purePart N ⊓ Z ≤ M.pure.stabilizer p.y :=
    (inf_le_inf_left _ Z_le).trans (maximal.inf_centralizer.trans_le torus.le_stabilizer)
  obtain ⟨v, -, z, transversal⟩ :
      ∃ v ∈ A.realSpan, ∃ z, slice N p ∩ specialSubdomain C = {.mk p.y v z} :=
    hN.exists_slice_inter_specialSubdomain_graded_eq mem_Z pure isCompl.disjoint
      (by simp [isCompl.sup_eq_top]) (by simp [toric, isCompl_bot_top])
  exact ⟨C, _, C_small, transversal⟩

/-! ### Descent to the zero section -/

/-- **A small isogeny moves a torsion coset to the origin.** Let `σ.dim s` bound the size of
`M` (`SizeLE`). Let `p = (y, v, s)` be reduced, with the constant `σ s`, and let `v` lie
on a torsion coset of `B_ℝ` of complexity at most `σ s`. Then an endomorphism `κ` with entries at
most `σ (s + 50)` moves `p` into the subset `B_ℝ × W_ℂ` of the fibre over `y`. Pulling back by `κ`
does not change the parts in `𝔢`, `V` and `W` of any subalgebra. -/
theorem exists_sizeLE_hom_mem_coset_of_isTorsionCosetThrough {B : Submodule ℚ (α ⊕ α → ℚ)}
    (size : M.SizeLE (σ.dim s)) (coset : B.IsTorsionCosetThrough p.v (σ s))
    (reduced : p ∈ M.reducedSet (σ s)) :
    ∃ κ : M.Hom M, κ.SizeLE (σ (s + 50)) ∧ κ p ∈ M.coset B ⊤ p.y ∧
      ∀ U : LieSubalgebra ℚ (M.LieAlg ℚ), purePart (U.comap κ.lie) = purePart U ∧
        abelianPart (U.comap κ.lie) = abelianPart U ∧ toricPart (U.comap κ.lie) = toricPart U := by
  obtain ⟨small, t, ⟨pos, t_le⟩, b, near : (t : ℝ) • p.v - Int.cast ∘ b ∈ B.realSpan⟩ := coset
  -- The multiple `4 t p` has an integral translate with abelian coordinate `4 (t v - b) ∈ B_ℝ`.
  have on_coset : M.intTranslation (-b) 0 • p.dilate (4 * t : ℕ) ∈ M.coset B ⊤ p.y := by
    simp only [coset, intTranslation_smul, Point.translate]
    refine ⟨rfl, mem_of_eq_of_mem (funext fun _ => ?_) (B.realSpan.smul_mem 4 near), by simp⟩
    simp [mul_sub, mul_assoc, neg_add_eq_sub]
  -- The integral translation is not bounded. For a reduced point, a bounded endomorphism replaces
  -- the multiplication by `4 t` and the translation.
  have multiple_le : 4 * t ≤ σ (s + 5) := by small
  exact exists_sizeLE_hom_mem_coset (size.mono (by small)) multiple_le (pos := by omega)
    (reduced := reducedSet_mono (by small) reduced) (abelian := small.mono (by small))
    (toric := Submodule.spanSizeLE_top) (pairs := by simp) (mem := on_coset)

/-- **Descent to the zero section.** Let `p` have the pure coordinate `y` and the abelian coordinate
`v`, and let it be reduced (`reducedSet (σ s)`). Let `B` lie in the abelian part of the
Mumford–Tate algebra of `p` and define an abelian subvariety of the fibre over `y`
(`IsAbelianSubspace`), and let `v` lie on a torsion coset of it of complexity at most `σ s`
(`IsTorsionCosetThrough`). Let `σ.dim s` bound the size of `M` (`SizeLE`). Then a
special subdomain `X_R` of the product, whose Lie algebra `R` has integer generators at most
`σ (s + 110)`, is a descent (`IsDescent`) from `p` to a point `(y, 0, z)` with abelian coordinate
zero. -/
theorem IsAbelianSubspace.exists_isDescent {B} (stable : M.IsAbelianSubspace p.y B)
    (size : M.SizeLE (σ.dim s)) (coset : B.IsTorsionCosetThrough p.v (σ s))
    (le : B ≤ abelianPart (mumfordTateAlgebra p)) (reduced : p ∈ M.reducedSet (σ s)) :
    ∃ R z, R.SpanSizeLE (σ (s + 110)) ∧ IsDescent (M' := M) R p (.mk p.y 0 z) := by
  -- A small isogeny `κ` moves `v` into `B`. Then project along a slice through `κ p` to the zero
  -- section; this is a descent because the slice pulls back into the special closure of `p`.
  have hp : p ∈ M.domain := reduced.1.1
  obtain ⟨κ, κ_small, ⟨y_eq : (κ p).y = p.y, v_mem : (κ p).v ∈ B.realSpan, -⟩, parts⟩ :=
    exists_sizeLE_hom_mem_coset_of_isTorsionCosetThrough size coset reduced
  -- The direction is `N = B ⊕ L` with `L = [B, B]`. Its slice through `κ p` meets the zero section.
  set L := Submodule.map₂ (M.pairing ℚ) B B
  let N := graded (H := ⊥) (B := B) (L := L) ⊥ (by simp [Submodule.IsSubalgebra])
    (by simp) le_rfl
  obtain ⟨pure, abelian, toric⟩ : purePart N = ⊥ ∧ abelianPart N = B ∧ toricPart N = L :=
    parts_graded
  have hN : IsNormalizedBy N (κ p) := (y_eq ▸ stable).isNormalizedBy_graded v_mem
  -- The transversal `C` is the zero section over the orthogonal complement of `L`.
  let C := graded (M := M) (B := ⊥) (L := perp 1 L) ⊤ Submodule.isSubalgebra_top
    (by simp) (by simp)
  have compl : IsCompl L (perp 1 L) := NondegenerateOn.isCompl <| Submodule.disjoint_def.2
    fun x hx hx' => dotProduct_self_eq_zero.1 (by simpa using mem_perp.1 hx' x hx)
  obtain ⟨v, hv, z, transversal⟩ : ∃ v ∈ Submodule.realSpan ⊥, ∃ z,
      slice N (κ p) ∩ specialSubdomain C = {.mk (κ p).y v z} :=
    hN.exists_slice_inter_specialSubdomain_graded_eq (y_mem := by simp) (pure := by simp [pure])
      disjoint_bot_right (by simpa [abelian]) (by rwa [toric])
  obtain rfl : v = 0 := by simpa using hv
  -- The preimage of `N` has the same parts. They lie in those of the Mumford–Tate algebra.
  obtain ⟨pure', abelian', toric'⟩ : purePart (N.comap κ.lie) = ⊥ ∧
      abelianPart (N.comap κ.lie) = B ∧ toricPart (N.comap κ.lie) = L := by
    simpa only [pure, abelian, toric] using parts N
  have L_le : L ≤ toricPart (mumfordTateAlgebra p) :=
    (Submodule.map₂_le_map₂ le le).trans map₂_pairing_le_toricPart
  have inside : IsSliceInClosure (N.comap κ.lie) p := (hN.comap hp).isSliceInClosure_of_parts_le
    (pure'.trans_le bot_le) (abelian'.trans_le le) (toric'.trans_le L_le)
  -- So the projection graph `R` is a descent. It is small, because `κ`, `N` and `C` are.
  let R := κ.projectionGraph N C
  have descent : IsDescent R p (.mk (κ p).y 0 z) :=
    (κ.isDescent_projectionGraph hN transversal inside).1
  have B_small : B.SpanSizeLE (σ s) := coset.1
  have L_small : L.SpanSizeLE (σ (s + 10)) := size.spanSizeLE_map₂_pairing B_small
  have N_small : N.SpanSizeLE (σ (s + 50)) :=
    spanSizeLE_graded bot_le (B_small.mono (by small)) (L_small.mono (by small))
  have C_small : C.SpanSizeLE (σ (s + 50)) :=
    spanSizeLE_graded Submodule.spanSizeLE_top bot_le
      ((L_small.perp_one (by small [size.card_β])).mono (by small))
  replace size : M.SizeLE (σ.dim (s + 50)) := size.mono (by small)
  have R_small : R.SpanSizeLE (σ (s + 50 + 40)) :=
    κ.spanSizeLE_projectionGraph size size N_small κ_small C_small
  exact ⟨R, z, R_small.mono (by small), by rwa [y_eq] at descent⟩

end PolarizedMixedDatum

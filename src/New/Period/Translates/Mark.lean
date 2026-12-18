import New.Period.Denominator.CrudeDenominator
import New.Period.Translates.Components.ToralMatrix

/-!
# Marks and shifts

This file defines a Hodge class made from a torus, the *mark*, and the lattices in which its Galois
conjugates are nearly integral, given by *shifts*. They are the input of the two translates lemma
(`SliceIsogeny.Main`): among many such lattices, two differ by a rational automorphism that
generates an algebra nearly commuting with these conjugates modulo most small primes. Two similar
words are unrelated. For *mark* read "Hodge class at a point fixed by a torus", like an endomorphism
of a CM abelian variety. For *marking* read "Galois action on level structures": an automorphism of
`𝔤 ⊗ ℤ̂` by which an automorphism of `ℂ` acts on them (`T.Marking`). Markings conjugate the mark as
Galois conjugates an endomorphism of a Tate module.

`D` is a Lie algebra `𝔤` on `ℤⁿ` with a hermitian symmetric domain, `T` a tower of models of its
congruence quotients and `y` a point of the domain. The *lift* `L` (`ToralLift`) is a point `x`,
fixed by a rational torus, that plays the part of a point isogenous to `y` modulo a prime `p`;
`w = L.w` compares the level structures at `x` and `y` away from `p`. `X` is the Weil restriction
`𝔤 ⊗ F` from a totally real field `F ⊆ ℂ`, and `M` a rational subspace of `𝔤`, in use a subalgebra.

A matrix on `𝔤_ℂ` over `F` that is made from the torus and is a Killing-orthogonal projection
followed by an automorphism (`ToralMark`) is a block of a rational matrix on `𝔤 ⊗ F`, the *mark*.
Main result (`exists_isHodgeMatrix`): if a marking `u` goes from `x` to a Galois conjugate `x'`,
the conjugates of the mark by `u ⊗ 1` over `ℚ_l`, for all primes `l`, come from one rational
matrix, a Hodge class at the point `x' ⊗ 1` of `X` of norm at most that of the identity.
Idea: a marking carries the block to a matrix of the same kind at `x'`, which descends to
`ℚ`. A *shift* (`IsShift`) is an adelic matrix `g` on `𝔤 ⊗ F` in whose lattice `g⁻¹ ℤ̂ⁿ` the Galois
conjugates of the mark have a given denominator, and `IsSmall` collects the standing bounds. The
folders `SliceIsogeny`, `FewLattices` and `Denominator` use these notions.
-/

open ConjAct Matrix Matrix.GeneralLinearGroup FiniteAdele

noncomputable section

namespace HermitianDatum.CongruenceTower.ToralLift

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {y : Fin n → ℝ} {L : T.ToralLift y}
  {X : D.WeilRestriction} {M : Submodule ℚ (Fin n → ℚ)}

variable (L X M) in
/-- A matrix `A` on `𝔤_ℂ` *made from the torus* of `L`, like a polynomial in a complex
multiplication. Precisely, `A` is a Killing-orthogonal projection followed by an automorphism, has
its entries in `F` and commutes with the automorphisms that fix pointwise the centraliser `Z(mt)` at
the point `x` of `L`, which contains the torus (`IsToral`). To make `A` rational, view it as a map
from the copy `ς` of `𝔤_ℂ` in `(𝔤 ⊗ F)_ℂ` to the first one, that of the inclusion `F ⊆ ℂ`. It is
then a block of a rational matrix on `𝔤 ⊗ F`, the *mark* (`matrix`), a Hodge class at `x` that
distinguishes the translates of `x` from those of `y`. The number `q` is the denominator allowed for
it. The structure holds the block, and the mark is derived from it. The simplest example has `ς = 1`
(`MarksDegrees`): for `𝔰𝔩₂`, `F = ℚ` and a lift with Frobenius `π`, let `A` be the projection onto
the line of `2 π - a_p` and `q = 4 p - a_p²`; then the mark is `A`. The class `graphMark`, in
`Denominator.Parabolic.ModulusBound`, joins two copies like the graph of an isogeny. -/
structure ToralMark where
  /-- An automorphism of `ℂ`; its restriction to `F` indexes the source copy of `𝔤_ℂ`. -/
  ς : ℂ ≃+* ℂ
  /-- The automorphism `ς` maps `F` into itself. -/
  apply_mem : ∀ z ∈ X.F, ς z ∈ X.F
  /-- The block of the mark from the copy `ς` to the first. -/
  A : Matrix (Fin n) (Fin n) ℂ
  /-- The matrix `A` is over `F` and commutes with the automorphisms that fix `Z(mt)` at `x`. -/
  isToral : D.IsToral L.x X.F A
  /-- It is a Killing-orthogonal projection followed by an automorphism; this bounds its norm. -/
  exists_eq : ∃ a ∈ D.autGroup ℂ, ∃ V, A = a.1 * D.proj V
  /-- The denominator allowed for the conjugates of the mark in `IsShift`. -/
  q : ℕ
  q_pos : 0 < q
  /-- The number `q` is also a denominator of the projection onto `M`. -/
  den_dvd : D.den M ∣ q

namespace ToralMark

variable (S : L.ToralMark X M)

/-- The *mark*: a rational matrix on `𝔤 ⊗ F` whose first component is `A` applied to the component
`ς` (`hasBlock`). Being rational, it is the descent of `A` from `F` to `ℚ`. -/
def matrix : Matrix (Fin X.lieDim) (Fin X.lieDim) ℚ :=
  (X.exists_hasBlock S.isToral.mem S.apply_mem).choose

/-- The first component of `m a`, for the mark `m`, is `A` applied to the component `ς` of `a`. -/
theorem hasBlock : X.HasBlock (Rat.castHom ℂ) 1 S.ς S.matrix S.A :=
  (X.exists_hasBlock S.isToral.mem S.apply_mem).choose_spec

/-- **The mark is an absolute Hodge class**, in an `l`-adic sense (there is no de Rham component).
Let an automorphism `ψ` of `ℂ` carry the lift `x` to `x'`, with the marking `u`. Then there is one
rational matrix `A'` that equals the conjugate of the mark by `u ⊗ 1` over `ℚ_l` for every prime
`l`, commutes with `ad (x' ⊗ 1)` and has at most the Hodge norm of the identity (`IsHodgeMatrix`).
The model is an endomorphism of an abelian variety, which gives one of each conjugate variety. -/
theorem exists_isHodgeMatrix {ψ x' u} (marking : T.Marking ψ L.x x' u) :
    ∃ A', X.datum.IsHodgeMatrix A' (X.diagonalPoint x') ∧ ∀ (l : ℕ) [Fact l.Prime],
      A'.map ((↑) : ℚ → ℚ_[l]) =
        toConjAct (localPart l (X.extendHom _ u.1)) • S.matrix.map (↑) := by
  -- Carry `A` to the conjugate point `x'`, and descend it there to a rational matrix `A'`.
  obtain ⟨g, aut, toral, conj⟩ := S.isToral.exists_isToral_conj marking
  obtain ⟨A', block⟩ := X.exists_hasBlock toral.mem S.apply_mem
  -- Automorphisms preserve the Killing norm square, and that of a projection is its rank.
  obtain ⟨a, ha, V, eq⟩ := S.exists_eq
  have norm : D.killingNormSq (toConjAct g • S.A) = ((D.proj V).rank : ℚ) := by
    rw [units_smul_def, ofConjAct_toConjAct, D.isKilling.killingNormSq_mul_aut _ (inv_mem aut),
      D.isKilling.killingNormSq_aut_mul _ aut, eq, D.isKilling.killingNormSq_aut_mul _ ha,
      D.isKilling.killingNormSq_proj, Rat.cast_natCast]
  refine ⟨A', X.isHodgeMatrix block (T.mem_of_marking marking).2 toral.commute_ad_map
    (mod_cast rank_le_width _) norm, fun l _ ↦ ?_⟩
  -- At a place `v` over `l` both matrices have the blocks `u φ(A) u⁻¹`.
  obtain ⟨v⟩ : Nonempty (PadicPlace l) := inferInstance
  refine X.ext_eval v.ofPadic fun φ ↦ ?_
  have moved : X.HasBlock v.ofPadic φ (S.ς.trans φ)
      (toConjAct (localPart l (X.extendHom _ u.1)) • S.matrix.map (↑))
      ((toConjAct g • S.A).map φ) := by
    rw [conj l v φ]
    exact S.hasBlock.ratCast.conj u
  exact block.ratCast.trans moved.symm

variable (σ τ : GrowthScale) (s : ℕ) (k : IntermediateField ℚ ℂ)

/-- The standing bounds of the two translates lemma, which make its conclusions polynomial in the
degree and height of `y`. They use scales `σ` and `τ` (`GrowthScale`: increasing sequences of
bounds, with smaller bounds `τ.dim s` for exponents). The term `σ s` bounds the constants of the
tower, which is quasi-split. The term `τ s` bounds the degree and height of `y` over the field `k`,
the constant of a Siegel set that contains `y` and the logarithms of the denominators of `[mt, mt]`
and `Z(mt)` (`HasCrudeDenominator`), the field `F`, the lift and `q`. -/
structure IsSmall : Prop extends T.HasCrudeDenominator y σ τ s k where
  /-- The field `F` has degree at most `τ.dim s` and discriminant at most `τ s`. -/
  isSmallNumberField : X.F.IsSmallNumberField τ s
  /-- The prime `p` and the denominators of the isogeny and of the torus are at most `τ s`. -/
  size_le : L.size ≤ τ s
  /-- The denominator allowed for the mark is at most `τ s`. -/
  q_le : S.q ≤ τ s

/-- The Galois conjugates of the mark `m` at a prime `r`: the `r`-adic matrices `(u w) m (u w)⁻¹`,
where `w = L.w` transports `m` from the lift to `y` and `u` runs over the markings from `y` to
itself over `k` (`galoisImage`). This is the set `𝒪` to which `IsFarFromCommuting` is applied. -/
def galoisOrbit (r : ℕ) [Fact r.Prime] : Set (Matrix (Fin X.lieDim) (Fin X.lieDim) ℚ_[r]) :=
  {toConjAct (localPart r (X.extendHom _ (u * L.w).1)) • S.matrix.map (↑) | u ∈ T.galoisImage k y}

/-- A *shift*: an invertible adelic matrix `g` on `𝔤 ⊗ F`, of a denominator that may be large, such
that conjugation by `g` takes the Galois conjugates of the mark to matrices of the denominator
`q = S.q`. That is, `q` times each conjugate preserves the lattice `g⁻¹ ℤ̂ⁿ`; only this lattice
matters (`IsShift.mul_left`), and `IsBoundedIn` in `FewLattices.Main` describes such lattices place
by place. The model is the lattice of traceless endomorphisms of the Tate module of a curve
isogenous over `ℚ` to an elliptic curve (`Translates.Defs`). A rational automorphism `a` with the
lattice of `g` gives a point `a y` of the Hecke orbit, and the determinant method counts conditions
at these points. The trivial example is `g = 1`, if the conjugates of the mark have the denominator
`q`. Then many shifts come from the maps `exp (j ad e)`, `j ∈ ℕ`, at one prime `l ≠ p`, for an
`l`-adic nilpotent `e` of the subalgebra `M`, of large denominator, such that `ad e` commutes with
these conjugates (`FewLattices.DegreeDivisibility`). -/
structure IsShift (g : GL (Fin X.lieDim) FiniteAdele) : Prop where
  /-- The lattice of `g` is that of a rational automorphism of the domain. -/
  mem : X.datum.HasRationalLattice g
  /-- At the prime `p` of the lift, `q` is a denominator of `g` and `g⁻¹`. -/
  isBounded : (padicAbs L.p).IsBoundedWithInverse ‖(S.q : ℚ_[L.p])‖⁻¹ (localPart L.p g)
  /-- At each prime `l`, the conjugates by `g` of the Galois conjugates of the mark have the
  denominator `q`. -/
  norm_mark_le : ∀ (l : ℕ) [Fact l.Prime], ∀ m ∈ S.galoisOrbit k l,
    (padicAbs l).matrixNorm (toConjAct (localPart l g) • m) ≤ ‖(S.q : ℚ_[l])‖⁻¹
  /-- The conjugate of the projection onto `M ⊗ F` has the denominator `q ^ 3`. In use `g` commutes
  with the projection off `p`, and at `p` each of the three factors has the denominator `q`. -/
  norm_proj_le : ∀ (l : ℕ) [Fact l.Prime], (padicAbs l).matrixNorm (toConjAct (localPart l g) •
    (tensorOne (finProdFinEquiv (n := Module.finrank ℚ X.F)) (D.proj M)).map (↑)) ≤
      ‖((S.q ^ 3 : ℕ) : ℚ_[l])‖⁻¹

variable {S σ τ s k}

/-- Under the standing bounds, the structure constants and the Killing determinant of `𝔤 ⊗ F` are at
most `τ (s + 100)`, and its base point is special with the same bound
(`HasSmallSpecialBasePoint`). -/
theorem IsSmall.hasSmallSpecialBasePoint (h : S.IsSmall σ τ s k) :
    X.datum.HasSmallSpecialBasePoint τ (s + 100) :=
  (h.isBoundedQuasiSplit.hasSmallSpecialBasePoint_datum h.isSmallNumberField).mono (by omega)

/-- The standing bounds remain true for a scale `υ` with `υ.dim = τ.dim` and `τ s ≤ υ s`. -/
theorem IsSmall.of_le (h : S.IsSmall σ τ s k) {υ} (dim_eq : υ.dim = τ.dim) (le : τ s ≤ υ s) :
    S.IsSmall σ υ s k :=
  ⟨h.1.of_le dim_eq le_rfl le, h.isSmallNumberField.of_dim_eq dim_eq le, h.size_le.trans le,
    h.q_le.trans le⟩

/-- To be a shift depends only on the lattice: if `g` is one, so is `κ g` for each `κ ∈ GL(ℤ̂)`. -/
theorem IsShift.mul_left {g κ} (hg : S.IsShift k g) (integral : HasDenominator 1 κ) :
    S.IsShift k (κ * g) := by
  -- Conjugation by the integral `κ` does not raise norms.
  have le (l) [Fact l.Prime] (m : Matrix (Fin X.lieDim) (Fin X.lieDim) ℚ_[l]) :
      (padicAbs l).matrixNorm (toConjAct (localPart l κ) • m) ≤ (padicAbs l).matrixNorm m := by
    simpa [units_smul_def] using (integral l).matrixNorm_conj_le (A := m) le_rfl
  obtain ⟨a, aut, near⟩ := hg.mem
  exact {
    mem := ⟨a, aut, by simpa [mul_assoc] using near.mul integral.inv⟩
    isBounded := by simpa using (integral _).mul hg.isBounded
    norm_mark_le l _ m hm := by grw [map_mul, map_mul, mul_smul, le, hg.norm_mark_le l m hm]
    norm_proj_le l _ := by grw [map_mul, map_mul, mul_smul, le, hg.norm_proj_le] }

end ToralMark

end HermitianDatum.CongruenceTower.ToralLift

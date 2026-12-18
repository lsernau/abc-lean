import Lib.Lie.Norm.IntegralTorus
import New.Extras.MumfordTate.IntegralCocharacter
import New.Period.Denominator.Envelope.DisjointSupports
import New.Period.GaloisImage.HodgeTate.Main

/-!
# Mumford–Tate outside abelian type, factor by factor

This file proves a part of the Mumford–Tate conjecture for points of congruence towers of adjoint
type, which are not identified with canonical models of Shimura varieties. It is a by-product of
the step *Large orbits*, and no other proof uses it. Let `y` be a point of a tower
over a number field, `mt ⊆ 𝔤` its Mumford–Tate algebra, `g_l ⊆ 𝔤_ℂ` the Lie algebra of its `l`-adic
Galois image, and `s_l = [g_l, g_l]`; the glossary below has the definitions.

**Main theorem** (`CongruenceTower.map_le_map_derivedGaloisLieAlgebra`). Let `U` be a simple ideal
of `mt` that is not of abelian type, and `ε` the projection of `𝔤_ℂ` onto one of its simple factors.
Then

  `ε U_ℂ ⊆ ε s_l`.

If `[mt, mt]_ℂ` is simple and not of abelian type, it lies in `g_l`
(`CongruenceTower.complexSpan_derivedMumfordTateAlgebra_le_galoisLieAlgebraAt`). In general
`U_ℂ ⊆ g_l` is not proved. Factors of abelian type and the centre of `mt` are not treated.

The idea is to compare the image `𝔥` of `s_l` in a simple quotient `𝔭` of `[mt, mt]_ℂ` with `𝔭`
through the eigenvalues of its coweights.
1. Let the tower be canonical and of deep level, with a special base point, let `𝔤` be quasi-split
   at every prime (`CongruenceTower.IsSmall`), and let the quotient map extend to `𝔤_ℂ`. Then `𝔥` is
   simple, and its coweights have integer eigenvalues on `𝔭`
   (`CongruenceTower.exists_le_degrees_coweight`). This is the arithmetic step. A Cartan subalgebra
   of `s_l` is the centraliser in `s_l` of the logarithm of a Frobenius element, so it lies in a
   torus with a rational structure (Serre's Frobenius tori), and a count of Hecke translates
   controls the eigenvalues at other primes
   (`New.Period.Translates.FewLattices.DegreeDivisibility`).
2. Outside abelian type this forces `𝔥 = 𝔭` (`CongruenceTower.map_derivedGaloisLieAlgebra_eq`), by
   the Lie theory of `IntegralCocharacter`. The Hodge–Tate property carries the type over to the
   Galois side.
3. Any `y` has an adjoint cover, which meets the hypotheses of step 1, so `s_l` projects onto each
   simple ideal of `U_ℂ` (`CongruenceTower.map_proj_derivedGaloisLieAlgebra`). A form of Goursat's
   lemma then gives the main theorem.

Read `CoweightEmbedding`, `IntegralCocharacter`, then this file, where the section on Goursat's
lemma can be left to the end.

## Glossary

* *Datum* `D`: a semisimple Lie algebra `𝔤` over `ℤ` with a hermitian symmetric domain in `𝔤_ℝ`.
* *Tower* `T`: a quasi-projective model of an arithmetic quotient of the domain over a number field,
  with the Galois action on its congruence covers. It is *canonical* (`IsCanonical`) if this action
  comes from automorphisms of the ring of modular forms. `T.IsDefinedOver k y` says that `y` has
  coordinates in the number field `k`.
* `mt`: the least rational subalgebra whose real span contains `y`. A point `y ∈ 𝔤_ℝ` gives the
  complex structure there, so `ad y` has the eigenvalues `0`, `± i`; its *Hodge cocharacter* is
  `-i y ∈ 𝔤_ℂ`.
* `g_l` (`galoisLieAlgebraAt`): an automorphism of `ℂ` over `k` permutes the points over `y` in the
  congruence covers as an element of `Aut (𝔤 ⊗ ℤ̂)` does, its *marking*. The logarithms of the
  `l`-components of the markings span a Lie algebra in `𝔤 ⊗ ℚ_l`, and `g_l` is its complex span
  through a place `v : ℂ ≃ ℂ_l`. The model is `𝔤 = 𝔰𝔭(2 g)`, where the marking is conjugation by the
  action on the Tate module. `s_l` is `derivedGaloisLieAlgebra`.
* `D.proj 𝔭`: the orthogonal projection onto `𝔭` for the Killing form of `𝔤_ℂ`.
* *Hodge–Tate property* (`exists_hodgeTate_cocharacter_conj_mem`): the part in `[mt, mt]_ℂ` of each
  `Aut ℂ`-conjugate of `-i y` has an inner conjugate in `s_l`.
* *Grading*: an `h` with `ad h` diagonalisable with integer eigenvalues, the *degrees*; it is
  *tripotent* if these are `0`, `± 1`. A coweight `ν` of a subalgebra of `𝔭` is *integral* if
  the eigenvalues of `ad ν` on `𝔭` are integers.
* *Two-step* representation, for a set of gradings: any two elements of the same nonzero degree for
  one of them act with product zero. The standard representation of `𝔰𝔭(2 g)`, on `H¹` of an
  abelian variety, is two-step for `-i y`; the adjoint one is not.
* *Nonabelian type*: no nonzero representation is two-step (`HasTwoStepRep` fails), by default for
  the `Aut ℂ`-conjugates of the Hodge cocharacter. This is the failure of Deligne's condition.
  In Deligne's classification such factors have type `E₆`, `E₇` or, in some cases, `D`.
* `D.IsSimpleIdeal A B`: `B` is a simple ideal of `A`, over `ℚ` or `ℂ`. `U.complexSpan` is `U_ℂ`.
* *Adjoint cover* of `y` (`AdjointCover`): a point of a canonical tower at which `mt` has zero
  centraliser, whose Lie algebra is quasi-split at all primes and maps onto `[mt, mt]_ℂ`, matching
  Hodge cocharacters and taking its `g_l` onto `s_l`. One exists (`nonempty_adjointCover`): project
  `y` to `[mt, mt]` and embed this diagonally in `[mt, mt] ⊗ F`, for a totally real field `F` that
  makes it quasi-split.
-/

open Matrix GeneralLinearGroup Submodule

noncomputable section

/-! ### Images of simple subalgebras -/

namespace LieLattice

variable {n m r : ℕ} {L : LieLattice n} {L' : LieLattice m} {𝔥 : Submodule ℂ (Fin n → ℂ)}
  {ψ : Matrix (Fin m) (Fin n) ℂ}

section

-- The linear map `ψ` preserves the brackets with elements of `𝔥`.
variable (hom : ∀ a ∈ 𝔥, ∀ b, ψ *ᵥ ⁅a, b⁆ = ⁅ψ *ᵥ a, ψ *ᵥ b⁆)
include hom

/-- If the image of a semisimple subalgebra is simple, it is the image of a simple ideal. -/
theorem IsSemisimpleSubalgebra.exists_map_eq (h𝔥 : L.IsSemisimpleSubalgebra 𝔥)
    (simple : L'.IsSimpleSubalgebra (𝔥.map ψ.mulVecLin)) :
    ∃ 𝔢, L.IsSimpleIdeal 𝔥 𝔢 ∧ 𝔢.map ψ.mulVecLin = 𝔥.map ψ.mulVecLin := by
  -- Some simple ideal `𝔢` has an image `≠ 0`, and this image is an ideal.
  obtain ⟨𝔢, ideal, ne⟩ : ∃ 𝔢, L.IsSimpleIdeal 𝔥 𝔢 ∧ ¬ 𝔢 ≤ ψ.mulVecLin.ker := by
    by_contra! kills
    exact simple.ne_bot (LinearMap.le_ker_iff_map.1 (h𝔥.le_of_forall_isSimpleIdeal kills))
  have stable : 𝔥.map ψ.mulVecLin ≤ (𝔢.map ψ.mulVecLin).normalizer := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨⁅a, b⁆, ideal.normalizes ha b hb, hom a ha b⟩
  exact ⟨𝔢, ideal, (simple.eq_bot_or_eq _ ⟨map_mono ideal.le, stable⟩).resolve_left
    (mt LinearMap.le_ker_iff_map.2 ne)⟩

/-- A homomorphism that is not zero on a simple subalgebra is injective on it. -/
theorem IsSimpleSubalgebra.disjoint_ker (h𝔥 : L.IsSimpleSubalgebra 𝔥) (ne : 𝔥.map ψ.mulVecLin ≠ ⊥) :
    Disjoint 𝔥 ψ.mulVecLin.ker := by
  refine by_contra fun meets ↦ ne <| LinearMap.le_ker_iff_map.1 <|
    h𝔥.le_of_not_disjoint (fun a ha b zero ↦ ?_) meets
  simp [hom a ha, show ψ *ᵥ b = 0 from zero]

end

/-- The image of a Chevalley basis under a homomorphism that is injective on its span. -/
abbrev Frame.map (F : L.Frame ℂ 𝔥 r) (hom : L.IsHom L' ψ)
    (disjoint : Disjoint 𝔥 ψ.mulVecLin.ker) : L'.Frame ℂ (𝔥.map ψ.mulVecLin) r :=
  { F with
    φ := ψ * F.φ
    isHom := hom.mul F.isHom
    injective a b same := F.injective <| LinearMap.disjoint_ker_iff_injOn.1 disjoint
      (F.mulVec_mem a) (F.mulVec_mem b) (by simpa using same)
    range_eq := by rw [mulVecLin_mul, LinearMap.range_comp, F.range_eq] }

end LieLattice

/-!
### Goursat's lemma

This section is on Lie algebras alone and is used only in the third step. Let the simple `W` project
onto a simple subalgebra `𝔥` of `𝔤_ℂ`. Then `W` could still be the graph of an isomorphism in a
subalgebra `𝔥 × 𝔥` of one simple factor of `𝔤_ℂ`. The lemma `le_sup_of_not_hasTwoStepRep` excludes
this outside abelian type: `𝔥` would act in two steps on the brackets of the second copy with `𝔤_ℂ`.
-/

/-- If `V` is spanned by its brackets, the centraliser of `[V, 𝔤]` is an ideal of `𝔤`. -/
theorem Submodule.isIdeal_centralizer_lie_top {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    {V : Submodule ℂ 𝔤} (perfect : V ≤ ⁅V, V⁆) : ⁅V, (⊤ : Submodule ℂ 𝔤)⁆.centralizer.IsIdeal := by
  -- Let `x` commute with `N = [V, 𝔤]`. Then `[w, x]` commutes with `[V, N]`, by Jacobi's identity.
  refine ⟨le_top, fun w _ x hx ↦ ?_⟩
  have zero {c} (hc : c ∈ V) (z : 𝔤) : ⁅x, ⁅c, z⁆⁆ = 0 := hx _ (lie_mem_lie hc trivial)
  have kills {c d} (hc : c ∈ V) (hd : d ∈ V) (z : 𝔤) : ⁅⁅w, x⁆, ⁅c, ⁅d, z⁆⁆⁆ = 0 :=
    calc _ = -⁅x, ⁅w, ⁅c, ⁅d, z⁆⁆⁆⁆ := by rw [lie_lie, zero hc, lie_zero, zero_sub]
      _ = ⁅x, ⁅⁅c, w⁆, ⁅d, z⁆⁆⁆ := by rw [lie_lie, lie_sub, zero hc, zero_sub]
      _ = 0 := by rw [leibniz_lie, zero hc, zero hd, zero_lie, lie_zero, add_zero]
  -- And `N = [[V, V], 𝔤]` lies in `[V, N]`.
  let Z := (LieAlgebra.ad ℂ 𝔤 ⁅w, x⁆).ker
  have brackets : ⁅V, V⁆ ≤ transporter ⊤ Z := lie_le_iff.2 fun c hc d hd z _ ↦
    lie_lie c d z ▸ sub_mem (kills hc hd z) (kills hd hc z)
  exact le_transporter.1 (perfect.trans brackets)

/-- For a grading in the degrees `-1, 0, 1`, three elements of one degree `k ≠ 0` act on `𝔤` with
product zero, as the degree `3 k` is too large. -/
theorem LieLattice.IsBoundedGrading.lie_lie_lie_eq_zero {n : ℕ} {L : LieLattice n}
    {μ a b c : Fin n → ℂ} {k} (short : L.IsBoundedGrading 1 μ) (ne : k ≠ 0)
    (ha : a ∈ L.degreePart μ k) (hb : b ∈ L.degreePart μ k) (hc : c ∈ L.degreePart μ k)
    (z : Fin n → ℂ) : ⁅a, ⁅b, ⁅c, z⁆⁆⁆ = 0 :=
  have twice : ⁅b, ⁅c, z⁆⁆ ∈ L.degrees μ (.Icc (2 * k - 1) (2 * k + 1)) :=
    lie_mem_degrees hb (lie_mem_degrees (U := .Icc (k - 1) (k + 1)) hc (short.ge trivial))
  short.lie_eq_zero ha twice

/-- **A form of Goursat's lemma.** Let the simple subalgebra `W` normalise the simple `𝔥` and
project onto it. Let `𝔥` be of nonabelian type for the tripotent elements `μ`, those with
`(ad μ)³ = ad μ`, that normalise `W` and `𝔥`: in no nonzero representation of `𝔥` do all pairs of
elements of one nonzero degree for one such `μ` have product zero (`HasTwoStepRep` fails). Then
`𝔥 ≤ W + Z`, where `Z` is the centraliser of `[𝔥, 𝔤]`. For semisimple `𝔤`, this `Z` is the sum of
the simple factors in which `𝔥` has no component. -/
theorem LieLattice.IsSimpleSubalgebra.le_sup_of_not_hasTwoStepRep {n : ℕ} {L : LieLattice n}
    {𝔥 W : Submodule ℂ (Fin n → ℂ)} (h𝔥 : L.IsSimpleSubalgebra 𝔥) (hW : L.IsSimpleSubalgebra W)
    (normalizes : W ≤ 𝔥.normalizer) (onto : W.map (L.proj 𝔥).mulVecLin = 𝔥)
    (nonabelian : ¬ L.HasTwoStepRep 𝔥 (L.tripotents (W.normalizer ⊓ 𝔥.normalizer))) :
    𝔥 ≤ W ⊔ ⁅𝔥, (⊤ : Submodule ℂ (Fin n → ℂ))⁆.centralizer := by
  -- Let `c d` be the part of `d ∈ W` that commutes with `𝔥`, so that `c W` is the second copy.
  let c := (1 - L.proj 𝔥).mulVecLin
  have c_eq (d) : c d = d - L.proj 𝔥 *ᵥ d := by simp [c]
  have central {d} (hd : d ∈ W) {a} (ha : a ∈ 𝔥) : ⁅a, c d⁆ = 0 :=
    c_eq d ▸ mem_centralizer_iff.1 (h𝔥.sub_proj_mem_centralizer (normalizes hd)) a ha
  have commute {d} (hd : d ∈ W) {a} (ha : a ∈ 𝔥) (z) : ⁅a, ⁅c d, z⁆⁆ = ⁅c d, ⁅a, z⁆⁆ := by
    rw [leibniz_lie, central hd ha, zero_lie, zero_add]
  have linear {μ} (hμ : μ ∈ 𝔥.normalizer) (d) : c ⁅μ, d⁆ = ⁅μ, c d⁆ := by
    rw [c_eq, c_eq, orthogonalProj_ad_comm hμ, lie_sub]
  -- It suffices that `𝔥` commutes with `N = [c W, 𝔤]`, as then `c W` lies in `Z`.
  let N := ⁅W.map c, (⊤ : Submodule ℂ (Fin n → ℂ))⁆
  have mem {d} (hd : d ∈ W) (z) : ⁅c d, z⁆ ∈ N := lie_mem_lie ⟨d, hd, rfl⟩ trivial
  have N_le {U} (mem : ∀ d ∈ W, ∀ z, ⁅c d, z⁆ ∈ U) : N ≤ U :=
    lie_le_iff.2 (Set.forall_mem_image.2 fun d hd z _ ↦ mem d hd z)
  suffices kills : 𝔥 ≤ N.centralizer by
    refine onto.ge.trans (Set.forall_mem_image.2 fun d hd ↦ ?_)
    have commutes : ⁅𝔥, (⊤ : Submodule ℂ (Fin n → ℂ))⁆ ≤ L.kerAd (c d) :=
      lie_le_iff.2 fun a ha z _ ↦ (commute hd ha z).symm.trans (kills ha _ (mem hd z))
    simpa [c_eq] using sub_mem_sup hd (mem_centralizer_iff'.2 commutes)
  -- So show that `𝔥` acts on `N` in two steps. Let `a` and `b ≠ 0` have the degree `k ≠ 0`.
  have stable : N ≤ 𝔥.transporter N := N_le fun d hd z ↦
    mem_transporter.2 fun a ha ↦ by simp [commute hd ha, mem hd]
  refine le_centralizer_of_not_hasTwoStepRep nonabelian (le_transporter_comm.1 stable) ?_
  rintro μ ⟨normal, short⟩ k ne a ha b hb
  obtain rfl | b_ne := eq_or_ne b 0
  · simp
  -- The `d` with `ad a ad b ad (c d) = 0` form an ideal `V` of `W`, since `c` preserves brackets.
  let K := (LieAlgebra.ad ℂ _ a ∘ₗ LieAlgebra.ad ℂ _ b).ker
  let V := W ⊓ (transporter ⊤ K).comap c
  have mem_V {d} : d ∈ V ↔ d ∈ W ∧ ∀ z : Fin n → ℂ, ⁅a, ⁅b, ⁅c d, z⁆⁆⁆ = 0 := by
    simp [V, K, mem_transporter']
  have ideal : W ≤ V.normalizer := fun w hw d hd ↦ by
    have hom : c ⁅w, d⁆ = ⁅c w, c d⁆ := by
      rw [linear (normalizes hw), c_eq w, sub_lie, central hd.1 (orthogonalProj_mem w), sub_zero]
    refine mem_V.2 ⟨hW.ad_mem w hw d hd.1, fun z ↦ ?_⟩
    simp [hom, commute hw hb.1, commute hw ha.1, (mem_V.1 hd).2]
  -- The projection is injective on `W`, so the lift `d` of `b` has the degree `k`, and so has
  -- `c d`.
  obtain ⟨d, hd, rfl : L.proj 𝔥 *ᵥ d = b⟩ := onto.ge hb.1
  have injective : Disjoint W (L.proj 𝔥).mulVecLin.ker := hW.disjoint_ker
    (fun w hw ↦ h𝔥.proj_mulVec_lie (normalizes hw))
    (onto.trans_ne h𝔥.ne_bot)
  have eigen : ⁅μ, d⁆ = (k : ℂ) • d :=
    LinearMap.disjoint_ker_iff_injOn.1 injective (normal.1 d hd) (W.smul_mem _ hd) <| by
      simp [orthogonalProj_ad_comm normal.2, mem_degreePart.1 hb.2]
  have degree : c d ∈ L.degreePart μ k :=
    mem_degreePart.2 (by rw [← linear normal.2, eigen, map_smul])
  -- So `d ≠ 0` lies in `V`, and `V = W`.
  have d_mem : d ∈ V := mem_V.2 ⟨hd, short.lie_lie_lie_eq_zero ne ha.2 hb.2 degree⟩
  have all : W ≤ V := hW.le_of_not_disjoint ideal fun disjoint ↦
    b_ne (by simp [show d = 0 from disjoint.le_bot ⟨hd, d_mem⟩])
  exact N_le (U := K) fun d hd ↦ (mem_V.1 (all hd)).2

/-!
### From the Hodge cocharacter to the Galois side

From here on the point `y` is defined over a number field `k` (`hy`). The hypothesis `hT`
(`CongruenceTower.IsSmall`) says that the tower is canonical and that `𝔤` is quasi-split at every
prime. Many theorems of `New.Period` on `g_l` are proved under it. It also bounds the data of the
tower and asks for a special base point and a deep level, which is what `σ` and `s` are for; their
values play no part here. The adjoint cover removes it from the final theorems.
-/

namespace HermitianDatum.CongruenceTower

variable {n l : ℕ} [Fact l.Prime] {D : HermitianDatum n} {T : D.CongruenceTower} {σ : GrowthScale}
    {s : ℕ}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ} {U : Submodule ℚ (Fin n → ℚ)}
  {v : PadicPlace l} {I : Submodule ℂ (Fin n → ℂ)}
  (hT : T.IsSmall σ s) (hy : T.IsDefinedOver k y)
include hT hy

omit hT in
variable (v) in
/-- Nonabelian type passes from the Hodge cocharacter `-i y` of the algebraic point `y` to the
Galois side, by the Hodge–Tate property (`exists_hodgeTate_cocharacter_conj_mem`). Let
`𝔭` be a simple ideal of `𝔪 = [mt, mt]_ℂ`, and let `s_l = [g_l, g_l]` normalise `W ≤ 𝔪`. If `𝔭` has
no nonzero two-step representation (`HasTwoStepRep`) for the `Aut ℂ`-conjugates of `-i y`, it has
none for the `μ` with `(ad μ)³ = ad μ` that normalise `W` and `𝔭`. -/
theorem not_hasTwoStepRep_tripotents {𝔭 W : Submodule ℂ (Fin n → ℂ)}
    (h𝔭 : D.IsSimpleIdeal (D.derivedMumfordTateAlgebra y).complexSpan 𝔭)
    (nonabelian : ¬ D.HasTwoStepRep 𝔭 (hodgeConjugates y))
    (le : W ≤ (D.derivedMumfordTateAlgebra y).complexSpan)
    (normal : T.derivedGaloisLieAlgebra v y ≤ W.normalizer) :
    ¬ D.HasTwoStepRep 𝔭 (D.tripotents (W.normalizer ⊓ 𝔭.normalizer)) := by
  -- It suffices to conjugate each `φ (-i y)`, within the normaliser of `𝔭`, to such an element.
  refine fun abelian ↦ nonabelian (abelian.of_conj h𝔭.toIsSemisimpleSubalgebra ?_)
  rintro _ ⟨φ, rfl⟩
  set μ := φ ∘ hodgeCocharacter y
  set 𝔪 := (D.derivedMumfordTateAlgebra y).complexSpan
  -- Some `g` takes the part of `μ` in `𝔪` into the Galois Lie algebra. The rest centralises `𝔪`.
  obtain ⟨g, hg : g ∈ D.elementaryGroup 𝔪, part : g.1 *ᵥ D.proj 𝔪 *ᵥ μ ∈ _⟩ :=
    exists_hodgeTate_cocharacter_conj_mem v hy φ
  have rest : g.1 *ᵥ μ - g.1 *ᵥ D.proj 𝔪 *ᵥ μ ∈ 𝔪.centralizer :=
    D.mulVec_sub_mem_centralizer hg (sub_proj_mem_centralizer hy.mem φ)
  have keeps {V} (le : V ≤ 𝔪) (normal : T.derivedGaloisLieAlgebra v y ≤ V.normalizer) :
      g.1 *ᵥ μ ∈ V.normalizer := sup_centralizer_le_normalizer normal le <| by
    simpa [-mulVec_mulVec] using Submodule.add_mem_sup part rest
  have both : g.1 *ᵥ μ ∈ W.normalizer ⊓ 𝔭.normalizer := ⟨keeps le normal,
    keeps h𝔭.le ((derivedGaloisLieAlgebra_le_complexSpan hy.mem).trans h𝔭.normalizes)⟩
  have tripotent : D.IsBoundedGrading 1 (g.1 *ᵥ μ) :=
    (isBoundedGrading_comp_hodgeCocharacter hy.mem φ).map (D.elementaryGroup_le_autGroup hg)
  exact ⟨g, D.elementaryGroup_mono h𝔭.normalizes hg, g.1 *ᵥ μ, ⟨both, tripotent⟩, by simp [μ]⟩

/-!
### Steps 1 and 2: simple quotients

In this section `hT` holds, and `ψ` is a homomorphism from `𝔤_ℂ` onto a simple algebra `𝔭`, which is
already the image of a simple ideal `𝔢` of `[mt, mt]_ℂ`. Let `𝔥` be the image of `𝔰 = s_l`.
-/

section

variable {m : ℕ} {L : LieLattice m} {ψ : Matrix (Fin m) (Fin n) ℂ} {𝔢 : Submodule ℂ (Fin n → ℂ)}
  (hom : D.IsHom L ψ) (simple : L.IsSimpleSubalgebra ψ.mulVecLin.range)
  (ideal : D.IsSimpleIdeal (D.derivedMumfordTateAlgebra y).complexSpan 𝔢)
  (onto : 𝔢.map ψ.mulVecLin = ψ.mulVecLin.range)
include hom simple ideal onto

local notation "𝔰" => derivedGaloisLieAlgebra T v y
local notation "𝔭" => LinearMap.range (mulVecLin ψ)
local notation "𝔥" => Submodule.map (mulVecLin ψ) 𝔰

omit hT hy ideal in
/-- What commutes with `𝔢` has the image zero. -/
theorem centralizer_le_ker : 𝔢.centralizer ≤ ψ.mulVecLin.ker := fun a ha ↦ by
  have central : ψ *ᵥ a ∈ (𝔢.map ψ.mulVecLin).centralizer := hom.map_centralizer_le ⟨a, ha, rfl⟩
  exact simple.eq_zero_of_mem_centralizer ⟨a, rfl⟩ (by rwa [onto] at central)

variable (v) in
/-- Let `y` be defined over a number field, on a small tower (`IsSmall`: canonical, quasi-split).
Let `ψ` be a homomorphism from `𝔤_ℂ` onto a simple algebra `𝔭` that maps a simple ideal `𝔢` of
`[mt, mt]_ℂ` onto `𝔭`. Then only zero in `𝔭` commutes with `𝔥 = ψ 𝔰`, where `𝔰 = [g_l, g_l]`. -/
theorem disjoint_centralizer_map : Disjoint 𝔭 (𝔥).centralizer := by
  -- The map `ψ` is an isomorphism from `𝔢` to `𝔭`, and only zero in `[mt, mt]_ℂ` commutes with `𝔰`,
  -- by Tate's conjecture for centralisers (`centralizer_galoisLieAlgebraAt`).
  refine disjoint_def.2 fun z hz central ↦ ?_
  obtain ⟨x, hx, rfl : ψ *ᵥ x = z⟩ := onto.ge hz
  have injective : Disjoint 𝔢 ψ.mulVecLin.ker :=
    ideal.disjoint_ker (fun a _ ↦ hom.mulVec_lie a) (onto.trans_ne simple.ne_bot)
  have commutes (b) (hb : b ∈ 𝔰) : ⁅b, x⁆ = 0 := by
    have zero : ψ *ᵥ ⁅b, x⁆ = 0 := by
      rw [hom.mulVec_lie, mem_centralizer_iff.1 central (ψ *ᵥ b) ⟨b, hb, rfl⟩]
    exact injective.le_bot
      ⟨ideal.normalizes (derivedGaloisLieAlgebra_le_complexSpan hy.mem hb) x hx, zero⟩
  have tate := (isEnvelope_derivedMumfordTateAlgebra hy.mem).disjoint_centralizer v hT hy
  rw [show x = 0 from tate.le_bot ⟨ideal.le hx, mem_centralizer_iff.2 commutes⟩, mulVec_zero]

variable (v) in
/-- **Simple images.** Under the hypotheses of `disjoint_centralizer_map` on the tower, `y`, `ψ` and
`𝔢`, the image `𝔥 = ψ 𝔰` of the derived Galois algebra `𝔰 = [g_l, g_l]` in `𝔭` is simple. -/
theorem isSimpleSubalgebra_map : L.IsSimpleSubalgebra 𝔥 := by
  have h𝔰 := isSemisimpleSubalgebra_derivedGaloisLieAlgebra (v := v) hy
  have nonzero : 𝔥 ≠ ⊥ := fun zero ↦ simple.ne_bot <|
    (disjoint_centralizer_map v hT hy hom simple ideal onto).eq_bot_of_le fun _ _ ↦ by
      simp [zero, mem_centralizer_iff]
  refine ⟨h𝔰.map hom, nonzero, fun V ⟨le, stable⟩ ↦ ?_⟩
  -- By disjoint supports the preimage `P` of an ideal `V`, or its complement, has the image zero.
  let P := 𝔰 ⊓ V.comap ψ.mulVecLin
  have normal : P.IsIdeal 𝔰 := h𝔰.ad_mem.isIdeal_inf fun a ha b hb ↦ by
    simpa [hom.mulVec_lie] using stable ⟨a, ha, rfl⟩ _ hb
  have kills := centralizer_le_ker hom simple onto
  obtain central | central := le_centralizer_or_of_isIdeal_derivedGaloisLie hT hy ideal normal
  · -- Here `V = ψ P = 0`.
    refine .inl (eq_bot_iff.2 fun x hx ↦ ?_)
    obtain ⟨a, ha, rfl⟩ := le hx
    exact kills (central ⟨ha, hx⟩)
  · -- Here each `a ∈ 𝔰` has the image of its part `b` in `P`.
    refine .inr (le.antisymm (Set.forall_mem_image.2 fun a ha ↦ ?_))
    obtain ⟨b, hb : b ∈ P, rest : a - b ∈ P.centralizer⟩ :=
      (h𝔰.of_isIdeal normal).exists_sub_mem_centralizer (normal.normalizes ha)
    have same : ψ *ᵥ a = ψ *ᵥ b :=
      LinearMap.sub_mem_ker_iff.1 (kills (central ⟨sub_mem ha hb.1, rest⟩))
    simpa [same] using hb.2

variable (v) in
/-- **The coweights of the Galois image are integral.** The image `𝔥` has a Chevalley basis
(`Frame`) such that for all its coweights `ν` the eigenvalues of `ad ν` on `𝔭` are integers. -/
theorem exists_le_degrees_coweight :
    ∃ r, ∃ G : L.Frame ℂ 𝔥 r, ∀ ν, 𝔭 ≤ L.degrees (G.coweight ν) .univ := by
  -- It is the image of a simple ideal `P` of `𝔰`. Map a Chevalley basis `F` of `P` whose Cartan
  -- subalgebra lies in the torus of a lift `Λ`.
  have image := isSimpleSubalgebra_map v hT hy hom simple ideal onto
  obtain ⟨P, hP, P_eq : P.map ψ.mulVecLin = 𝔥⟩ :=
    (isSemisimpleSubalgebra_derivedGaloisLieAlgebra hy).exists_map_eq
      (fun a _ ↦ hom.mulVec_lie a) image
  rw [← P_eq] at image ⊢
  obtain ⟨Λ, off, adapted, -⟩ := exists_isAdapted v hT hy
  obtain ⟨h, ⟨h_mem, grading⟩, toral : 𝔰 ⊓ D.kerAd h ≤ Λ.torusAt v, -⟩ :=
    adapted.exists_grading v hT hy off
  obtain ⟨F, central : F.cartan ≤ D.kerAd h⟩ :=
    hP.exists_mem_centralizer_cartan (hP.normalizes h_mem) grading.isSemisimple_ad
  have inside : F.cartan ≤ Λ.torusAt v := (le_inf (F.isCartanIn.le.trans hP.le) central).trans toral
  refine ⟨_, F.map hom (hP.disjoint_ker (fun a _ ↦ hom.mulVec_lie a) image.ne_bot), fun ν ↦ ?_⟩
  -- With `N = (9 n)!` the multiple `N ν` is a grading `w ρ` of `𝔤`, with degrees in `N ℤ` on `P`.
  let N := (9 * n).factorial
  obtain ⟨c, graded : D.IsBoundedGrading c (N • F.coweight ν)⟩ :=
    (F.isGradingElement_factorial_smul ν).exists_isBoundedGrading
  have on_P : P ≤ D.multipleDegrees N (N • F.coweight ν) :=
    (F.le_degrees_coweight ν).trans (D.multipleDegrees_nsmul (Nat.factorial_pos _)).ge
  obtain ⟨ρ, mem, ρ_eq : (v.actionAt Λ.w).1 *ᵥ ρ = N • F.coweight ν⟩ :=
    inside (nsmul_mem (F.coweight_mem_cartan ν) N)
  rw [← ρ_eq] at graded on_P
  -- So at some split place `w` the image of `ρ` has such degrees on `𝔢`.
  have moves : ¬ P ≤ 𝔢.centralizer := fun central ↦
    image.ne_bot (LinearMap.le_ker_iff_map.1 (central.trans (centralizer_le_ker hom simple onto)))
  obtain ⟨w, at_w : 𝔢 ≤ D.multipleDegrees N (Λ.transport w.v ρ)⟩ :=
    (adapted.eventually_le_multipleDegrees hT hy ideal off hP.normalizes moves
      (hP.le.trans (derivedGaloisLieAlgebra_le_complexSpan hy.mem)) mem
      graded.of_actionAt on_P).exists
  -- Return to `v` by an inner map `g`. It induces an inner map `g'` of `𝔭`, so `ψ g` maps `𝔢` onto
  -- `𝔭`.
  obtain ⟨_, _, marking⟩ := Λ.exists_marking
  let g := v.actionAt Λ.w / w.v.actionAt Λ.w
  have hg : g ∈ D.elementaryGroup ⊤ :=
    div_mem (marking.actionAt_mem_elementaryGroup v) (marking.actionAt_mem_elementaryGroup w.v)
  obtain ⟨g', hg', induces : g'.1 * ψ = ψ * g.1⟩ := hom.exists_mem_elementaryGroup D.isKilling hg
  have moved : 𝔢.map (ψ * g.1).mulVecLin = 𝔭 := by
    rw [← induces, mulVecLin_mul, Submodule.map_comp, onto,
      L.map_eq_of_mem_elementaryGroup (map_top ψ.mulVecLin ▸ hg') simple.ad_mem]
  have back : (ψ * g.1) *ᵥ Λ.transport w.v ρ = N • ψ *ᵥ F.coweight ν := by
    rw [← mulVec_mulVec, mulVec_mulVec ρ, ← Units.val_mul, div_mul_cancel, ρ_eq, mulVec_smul]
  -- So `N ψ ν` has degrees in `N ℤ` on `𝔭`.
  suffices 𝔭 ≤ L.multipleDegrees N (N • ψ *ᵥ F.coweight ν) by
    rwa [L.multipleDegrees_nsmul (Nat.factorial_pos _), F.coweight_apply, mulVec_mulVec] at this
  rw [← moved, ← back]
  exact map_le_iff_le_comap.2 fun x hx ↦
    (hom.mul (D.elementaryGroup_le_autGroup hg)).mulVec_mem_degrees (at_w hx)

/-- **The Galois image fills a quotient of nonabelian type.** Let the target of `ψ` be semisimple,
and let `𝔭` have no nonzero representation that is two-step for the tripotent elements that
normalise `𝔥` and `𝔭`. Then `𝔥 = 𝔭`. -/
theorem map_derivedGaloisLieAlgebra_eq (hL : L.IsKilling)
    (nonabelian : ¬ L.HasTwoStepRep 𝔭 (L.tripotents (normalizer 𝔥 ⊓ normalizer 𝔭))) : 𝔥 = 𝔭 := by
  -- The image `𝔥` is simple, has no centraliser in `𝔭`, and has integral coweights.
  obtain ⟨_, G, integral⟩ := exists_le_degrees_coweight v hT hy hom simple ideal onto
  exact G.eq_of_le_degrees_coweight LinearMap.map_le_range simple
    (isSimpleSubalgebra_map v hT hy hom simple ideal onto) hL
    (disjoint_centralizer_map v hT hy hom simple ideal onto) nonabelian integral

end

/-! ### Step 3: any point, through an adjoint cover -/

omit hT

section

variable {𝔭 : Submodule ℂ (Fin n → ℂ)}
  (h𝔭 : D.IsSimpleIdeal (D.derivedMumfordTateAlgebra y).complexSpan 𝔭)
  (nonabelian : ¬ D.HasTwoStepRep 𝔭 (hodgeConjugates y))
include h𝔭 nonabelian

/-- **Projection onto an ideal of nonabelian type.** Let `y` be a point over a number field with
Mumford–Tate algebra `mt`, and `𝔭` a simple ideal of `[mt, mt]_ℂ` that fails Deligne's condition for
abelian type (`HasTwoStepRep`, for the conjugates of the Hodge cocharacter). At every place the
orthogonal projection onto `𝔭` maps the derived Galois algebra `s_l = [g_l, g_l]` onto `𝔭`. -/
theorem map_proj_derivedGaloisLieAlgebra :
    (T.derivedGaloisLieAlgebra v y).map (D.proj 𝔭).mulVecLin = 𝔭 := by
  -- Follow the map of an adjoint cover `C` by the projection `π` onto `𝔭`. The composite `ψ` maps
  -- `[mt, mt]_ℂ` of the cover onto `𝔭`, and its Galois algebra onto the projection of `𝔰 = s_l`.
  obtain ⟨C⟩ := nonempty_adjointCover hy
  set 𝔰 := T.derivedGaloisLieAlgebra v y
  set π := (D.proj 𝔭).mulVecLin
  let ψ := D.proj 𝔭 * C.hom
  have hom : C.datum.IsHom D.toLieLattice ψ := LieLattice.isHom_iff_mulVec.2 fun a b ↦ by
    simp only [ψ, ← mulVec_mulVec, C.isHom.mulVec_lie]
    exact h𝔭.proj_mulVec_lie (h𝔭.normalizes (C.range_le ⟨a, rfl⟩)) _
  have map_eq (V : Submodule ℂ _) : V.map ψ.mulVecLin = (V.map C.hom.mulVecLin).map π := by
    rw [mulVecLin_mul, Submodule.map_comp]
  let 𝔲' := (C.datum.derivedMumfordTateAlgebra C.point).complexSpan
  have onto {V} (le : 𝔲' ≤ V) : V.map ψ.mulVecLin = 𝔭 := by
    rw [map_eq, h𝔭.map_proj_eq (h𝔭.le.trans (C.le_map.trans (map_mono le)))]
  have range : ψ.mulVecLin.range = 𝔭 := (Submodule.map_top _).symm.trans (onto le_top)
  have galois :
      (C.congruenceTower.derivedGaloisLieAlgebra v C.point).map ψ.mulVecLin = 𝔰.map π := by
    rw [map_eq, derivedGaloisLieAlgebra, (isSemisimpleSubalgebra_galoisLieAlgebraAt C.isSmall
      C.isDefinedOver C.stabilizer_eq_bot).perfect, C.map_galoisLieAlgebraAt]
  obtain ⟨𝔢, ideal, image : 𝔢.map ψ.mulVecLin = 𝔲'.map ψ.mulVecLin⟩ :=
    (isSemisimpleSubalgebra_complexSpan_derivedMumfordTateAlgebra C.isDefinedOver.mem).exists_map_eq
      (fun a _ ↦ hom.mulVec_lie a)
      (by rw [onto le_rfl]; exact h𝔭.1)
  -- The algebra `𝔰` normalises this projection, so step 2 applies.
  have keeps : 𝔰 ≤ (𝔰.map π).normalizer := fun a ha ↦ Set.forall_mem_image.2 fun b hb ↦
    ⟨_, isIdeal_derivedGaloisLieAlgebra.normalizes (isIdeal_derivedGaloisLieAlgebra.le ha) b hb,
      D.orthogonalProj_ad_comm (h𝔭.normalizes (derivedGaloisLieAlgebra_le_complexSpan hy.mem ha)) b⟩
  have type : ¬ D.HasTwoStepRep 𝔭 (D.tripotents ((𝔰.map π).normalizer ⊓ 𝔭.normalizer)) :=
    not_hasTwoStepRep_tripotents v hy h𝔭 nonabelian
      (Set.forall_mem_image.2 fun a _ ↦ h𝔭.le (orthogonalProj_mem a)) keeps
  rw [← galois, ← range] at type ⊢
  exact map_derivedGaloisLieAlgebra_eq C.isSmall C.isDefinedOver hom
    (by simpa only [range] using h𝔭.1) ideal (by rw [image, range, onto le_rfl]) D.isKilling type

/-- Step 3, sharpened by Goursat's lemma. With `y` and `𝔭` as in `map_proj_derivedGaloisLieAlgebra`,
we have `𝔭 ≤ s_l + Z` for the centraliser `Z` of `[𝔭, 𝔤_ℂ]`. This `Z` is the sum of the simple
factors of `𝔤_ℂ` in which `𝔭` has no component, so it vanishes under the projection onto any other
factor. -/
theorem le_derivedGaloisLieAlgebra_sup_centralizer_lie :
    𝔭 ≤ T.derivedGaloisLieAlgebra v y ⊔ ⁅𝔭, (⊤ : Submodule ℂ (Fin n → ℂ))⁆.centralizer := by
  -- Some simple ideal `W` of `s_l` projects onto `𝔭`.
  set 𝔰 := T.derivedGaloisLieAlgebra v y
  let π := (D.proj 𝔭).mulVecLin
  have le : 𝔰 ≤ (D.derivedMumfordTateAlgebra y).complexSpan :=
    derivedGaloisLieAlgebra_le_complexSpan hy.mem
  have stable : 𝔰 ≤ 𝔭.normalizer := le.trans h𝔭.normalizes
  have onto : 𝔰.map π = 𝔭 := map_proj_derivedGaloisLieAlgebra hy h𝔭 nonabelian
  obtain ⟨W, hW, eq : W.map π = 𝔰.map π⟩ :=
    (isSemisimpleSubalgebra_derivedGaloisLieAlgebra hy).exists_map_eq
      (fun a ha ↦ h𝔭.proj_mulVec_lie (stable ha))
      (by simpa only [π, onto] using h𝔭.1)
  grw [← hW.le]
  exact h𝔭.le_sup_of_not_hasTwoStepRep hW.1 (hW.le.trans stable) (eq.trans onto)
    (not_hasTwoStepRep_tripotents v hy h𝔭 nonabelian (hW.le.trans le) hW.normalizes)

end

/-- **Mumford–Tate outside abelian type, factor by factor** (the main theorem). Let `y` be a point
of any tower that is defined over a number field. Let `U` be a simple ideal of its Mumford–Tate
algebra `mt` that is not of abelian type: `U_ℂ` has no nonzero representation that is two-step for
all `Aut ℂ`-conjugates of the Hodge cocharacter. Let `ε` be the projection onto a simple factor `I`
of `𝔤_ℂ`. At every place the projection `ε s_l` of `s_l = [g_l, g_l]` contains `ε U_ℂ`, where `g_l`
is the `l`-adic Galois Lie algebra. This does not give `U_ℂ ≤ s_l`: it allows `s_l` to be the graph
of an isomorphism between two simple factors of `𝔤_ℂ`. -/
theorem map_le_map_derivedGaloisLieAlgebra (hU : D.IsSimpleIdeal (D.mumfordTateAlgebra y) U)
    (nonabelian : ¬ D.HasTwoStepRep U.complexSpan (hodgeConjugates y)) (hI : D.IsSimpleIdeal ⊤ I) :
    U.complexSpan.map (D.proj I).mulVecLin ≤ (T.derivedGaloisLieAlgebra v y).map
      (D.proj I).mulVecLin := by
  -- A simple ideal `𝔭` of `U_ℂ` is an ideal of `mt_ℂ`, and lies in `[mt, mt]_ℂ`.
  refine map_le_iff_le_comap.2
    (hU.toIsSemisimpleSubalgebra.piBaseChange.le_of_forall_isSimpleIdeal fun 𝔭 h𝔭 ↦ ?_)
  have normal : (D.mumfordTateAlgebra y).complexSpan ≤ 𝔭.normalizer := fun _ ha ↦
    hU.toIsSemisimpleSubalgebra.piBaseChange.normalizer_le_of_isIdeal h𝔭.toIsIdeal
      fun _ ↦ D.lie_mem_of_mem_piBaseChange hU.normalizes ha
  have ideal : D.IsSimpleIdeal (D.derivedMumfordTateAlgebra y).complexSpan 𝔭 :=
    { h𝔭 with
      le := h𝔭.le.trans (piBaseChange_mono (hU.perfect.ge.trans (lie_mono hU.le hU.le)))
      normalizes := (piBaseChange_mono derivedMumfordTateAlgebra_le).trans normal }
  -- A two-step representation of `𝔭` would pull back to `U_ℂ` along the projection.
  have type : ¬ D.HasTwoStepRep 𝔭 (hodgeConjugates y) := fun abelian ↦
    nonabelian <| abelian.of_isSimpleIdeal h𝔭 <| Set.range_subset_iff.2 fun φ ↦
      normal (comp_hodgeCocharacter_mem_mumfordTateAlgebra φ)
  -- The centraliser `Z` of `[𝔭, 𝔤_ℂ]` is an ideal of `𝔤_ℂ`.
  let Z := ⁅𝔭, (⊤ : Submodule ℂ (Fin n → ℂ))⁆.centralizer
  have kills {W : Submodule ℂ _} : I.centralizer ≤ W.comap (D.proj I).mulVecLin :=
    fun z hz ↦ by simp [hI.proj_eq_zero hz]
  by_cases commutes : Z ≤ I.centralizer
  · -- If it commutes with the factor, `ε` kills it.
    exact (le_derivedGaloisLieAlgebra_sup_centralizer_lie hy ideal type).trans
      (sup_le (le_comap_map ..) (commutes.trans kills))
  · -- Otherwise it contains the factor, which then commutes with `𝔭 = [𝔭, 𝔭]`. So `ε` kills `𝔭`.
    have inside : I ≤ Z :=
      hI.le_of_not_le_centralizer (isIdeal_centralizer_lie_top h𝔭.perfect.ge) commutes
    have le : I ≤ 𝔭.centralizer :=
      inside.trans (centralizer_antitone (h𝔭.perfect.ge.trans (lie_mono le_rfl le_top)))
    exact (le_transporter_comm.1 le).trans kills

/-- **The absolutely simple case.** Let `y` be a point of any tower that is defined over a number
field. Let `[mt, mt]_ℂ` be simple, with no nonzero two-step representation for the conjugates of the
Hodge cocharacter. At every place the `l`-adic Galois Lie algebra `g_l` contains `[mt, mt]_ℂ`. -/
theorem complexSpan_derivedMumfordTateAlgebra_le_galoisLieAlgebraAt
    (simple : D.IsSimpleSubalgebra (D.derivedMumfordTateAlgebra y).complexSpan)
    (nonabelian : ¬ D.HasTwoStepRep (D.derivedMumfordTateAlgebra y).complexSpan
      (hodgeConjugates y)) :
    (D.derivedMumfordTateAlgebra y).complexSpan ≤ T.galoisLieAlgebraAt v y := by
  -- It is the projection of `s_l`, which it contains.
  rw [← map_proj_derivedGaloisLieAlgebra (v := v) hy ⟨simple, le_rfl, simple.ad_mem⟩ nonabelian]
  rintro _ ⟨a, ha, rfl⟩
  have fixed := simple.nondegenerate.orthogonalProj_eq_self_iff.2
    (derivedGaloisLieAlgebra_le_complexSpan hy.mem ha)
  simpa [fixed] using isIdeal_derivedGaloisLieAlgebra.le ha

end HermitianDatum.CongruenceTower


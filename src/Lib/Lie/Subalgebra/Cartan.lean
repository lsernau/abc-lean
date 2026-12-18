import Lib.LinearAlgebra.Spectrum.MinimalDegree
import Lib.Chevalley.Group.Conjugacy
import Lib.Chevalley.RootSystem.Subalgebra
import Lib.Lie.Grading.Filtration
import Lib.Lie.Root.ChevalleyBasis
import Lib.Lie.Subalgebra.Simple

/-!
# Cartan subalgebras of semisimple subalgebras

This file sets up Cartan subalgebras for their conjugacy theorem, which `Lib.Lie.Root.Frame` proves.
Let `𝔤 = Kⁿ` be a Lie algebra with integer structure constants over a field of characteristic zero,
and call `s` semisimple if `ad s` is semisimple on `𝔤`. A Cartan subalgebra of `𝔥 ≤ 𝔤` is a subspace
of semisimple elements that is its own centraliser in `𝔥` (`IsCartanIn`). The notion is preserved by
extension of scalars.

A Cartan subalgebra has the same centraliser in `𝔤` as one of its elements
(`IsCartanIn.exists_kerAd_eq`). The proof takes a *regular* one: it is semisimple, and its minimal
polynomial has the largest degree (`IsRegularIn`).

Reference: Humphreys, Introduction to Lie Algebras and Representation Theory, 1972; Bourbaki, Lie
Groups and Lie Algebras, Chapters 7–9.
-/

open Matrix Submodule

noncomputable section

namespace LieLattice

variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]

/-- `𝔰` is a Cartan subalgebra of `𝔥`: it is its own centraliser in `𝔥` and consists of semisimple
elements. In characteristic zero this is the usual notion if `𝔥` is a semisimple subalgebra; for
other subalgebras it can be narrower. -/
structure IsCartanIn (𝔥 𝔰 : Submodule K (Fin n → K)) : Prop where
  /-- The subspace `𝔰` is its own centraliser in `𝔥`. -/
  inf_centralizer : 𝔥 ⊓ 𝔰.centralizer = 𝔰
  /-- The elements of `𝔰` act semisimply on the ambient Lie algebra. -/
  isSemisimple : ∀ s ∈ 𝔰, Module.End.IsSemisimple (L.ad K s).mulVecLin

variable {L} {𝔥 𝔰 𝔨 : Submodule K (Fin n → K)} {g : GL (Fin n) K} {a x : Fin n → K}

/-- Over a perfect field, a span of semisimple elements that is its own centraliser in `𝔥` is a
Cartan subalgebra of `𝔥`. -/
theorem IsCartanIn.of_span [PerfectField K] {S : Set (Fin n → K)} (spans : span K S = 𝔰)
    (eq : 𝔥 ⊓ 𝔰.centralizer = 𝔰)
    (semisimple : ∀ x ∈ S, Module.End.IsSemisimple (L.ad K x).mulVecLin) : L.IsCartanIn 𝔥 𝔰 := by
  -- The span is abelian, and a sum of commuting semisimple elements is semisimple.
  subst spans
  refine ⟨eq, fun x mem ↦ ?_⟩
  induction mem using span_induction with
  | mem x hx => exact semisimple x hx
  | zero => simp
  | add x y hx hy left right =>
    rw [map_add, mulVecLin_add]
    exact .add_of_commute
      ((commute_ad_of_lie_eq_zero ((eq.ge hx).2 y hy)).map toLinAlgEquiv') left right
  | smul c x _ hx => simpa using Module.End.IsSemisimple_smul c hx

/-- An automorphism takes semisimple elements to semisimple elements. -/
theorem isSemisimple_ad_mulVec (hg : g ∈ L.autGroup K) {s : Fin n → K}
    (hs : Module.End.IsSemisimple (L.ad K s).mulVecLin) :
    Module.End.IsSemisimple (L.ad K (g.1 *ᵥ s)).mulVecLin :=
  isSemisimple_of_mul_eq_mul (mulVec_injective_of_isUnit g⁻¹.isUnit)
    (by simpa [-coe_units_inv] using (inv_mem hg (g.1 *ᵥ s)).symm) hs

/-- A semisimple element stays semisimple after an extension of perfect fields. -/
theorem isSemisimple_ad_comp [PerfectField K] {E : Type} [Field E] [PerfectField E] (φ : K →+* E)
    (ha : Module.End.IsSemisimple (L.ad K a).mulVecLin) :
    Module.End.IsSemisimple (L.ad E (φ ∘ a)).mulVecLin :=
  L.map_ad a φ ▸ (isSemisimple_map_iff φ).2 ha

/-- The centraliser of a subspace lies in that of each of its elements. -/
theorem centralizer_le_kerAd (ha : a ∈ 𝔥) : 𝔥.centralizer ≤ L.kerAd a :=
  fun _ central ↦ mem_centralizer_iff.1 central a ha

/-! ### Regular elements -/

variable (L 𝔥) in
/-- On every subspace the degree of the minimal polynomial of `ad a` has a maximum. -/
theorem exists_isMaxOn_minpolyDegree : ∃ a ∈ 𝔥, IsMaxOn (minpolyDegree ∘ L.ad K) 𝔥 a :=
  have bounded : BddAbove ((minpolyDegree ∘ L.ad K) '' 𝔥) :=
    ⟨_, Set.forall_mem_image.2 fun _ _ ↦ minpolyDegree_le_card⟩
  have ⟨_, ⟨a, ha, rfl⟩, largest⟩ := bounded.exists_isGreatest_of_nonempty ⟨_, 0, zero_mem _, rfl⟩
  ⟨a, ha, fun b hb ↦ largest ⟨b, hb, rfl⟩⟩

/-- The largest degree stays the largest after extension of scalars. -/
theorem isMaxOn_minpolyDegree_span {E : Type} [Field E] [CharZero E] (φ : K →+* E)
    (largest : IsMaxOn (minpolyDegree ∘ L.ad K) 𝔥 a) :
    IsMaxOn (minpolyDegree ∘ L.ad E) (span E ((φ ∘ ·) '' (𝔥 : Set (Fin n → K)))) (φ ∘ a) := by
  -- A combination of elements `z` of `𝔥` has at most the degree of a combination with integer
  -- coefficients, which lies in `𝔥`.
  intro b hb
  obtain ⟨t, ht, c, rfl⟩ := (mem_span_image_iff_exists_fun E).1 hb
  obtain ⟨k, -, le⟩ := exists_grid_point_le_minpolyDegree
    (L.ad E ∘ₗ Fintype.linearCombination E fun z : t ↦ φ ∘ z.1) c 0
  have integral : ∑ z, (k z : E) • φ ∘ z.1 = φ ∘ ∑ z, k z • z.1 := by simp [funext_iff]
  calc (L.ad E (∑ z, c z • φ ∘ z.1)).minpolyDegree
    _ ≤ (L.ad E (φ ∘ ∑ z, k z • z.1)).minpolyDegree := by
      simpa only [← integral, Pi.zero_apply, zero_add] using! le
    _ ≤ (L.ad E (φ ∘ a)).minpolyDegree := by
      simpa only [← map_ad, minpolyDegree_map] using!
        largest (sum_mem fun z _ ↦ nsmul_mem (ht z.2) _)

variable (L 𝔥 a) in
/-- `a` is a regular semisimple element of the subspace `𝔥`. What commutes with `a` in `𝔥` then acts
by polynomials in `ad a` (`ad_mem_adjoin`), so for a reductive `𝔥` the element is regular in `𝔥` in
the usual sense, though not always in `𝔤`. Semisimplicity has to be asked for: in `𝔰𝔩₂` a
nilpotent element has the largest degree `3` too. -/
structure IsRegularIn : Prop where
  mem : a ∈ 𝔥
  /-- The minimal polynomial of `ad a` has the largest degree among the elements of `𝔥`. -/
  isMaxOn : IsMaxOn (minpolyDegree ∘ L.ad K) 𝔥 a
  isSemisimple : Module.End.IsSemisimple (L.ad K a).mulVecLin

/-- Let `a` be regular in `𝔥`. If `b ∈ 𝔥` commutes with `a`, then `ad b` is a polynomial in `ad a`,
as no `c a + b` has a larger degree than `a`. -/
theorem IsRegularIn.ad_mem_adjoin [CharZero K] (ha : L.IsRegularIn 𝔥 a) {b}
    (hb : b ∈ 𝔥 ⊓ L.kerAd a) : L.ad K b ∈ Algebra.adjoin K {L.ad K a} :=
  mem_adjoin_of_minpolyDegree_smul_add_le ha.isSemisimple (commute_ad_of_lie_eq_zero hb.2)
    fun c ↦ by
      simpa only [← map_add, ← map_smul] using! ha.isMaxOn (add_mem (𝔥.smul_mem c ha.mem) hb.1)

/-- What commutes with a regular element `a` of `𝔥` commutes with the centraliser of `a` in a
subspace of `𝔥`. -/
theorem IsRegularIn.kerAd_le_centralizer [CharZero K] (ha : L.IsRegularIn 𝔥 a) (le : 𝔨 ≤ 𝔥) :
    L.kerAd a ≤ (𝔨 ⊓ L.kerAd a).centralizer :=
  le_transporter_comm.1 fun _ hb ↦ kerAd_le_of_mem_adjoin (ha.ad_mem_adjoin ⟨le hb.1, hb.2⟩)

/-- A regular element `a` of `𝔥` and its centraliser in `𝔥` have the same centraliser. -/
theorem IsRegularIn.centralizer_inf_kerAd [CharZero K] (ha : L.IsRegularIn 𝔥 a) :
    (𝔥 ⊓ L.kerAd a).centralizer = L.kerAd a :=
  le_antisymm (centralizer_le_kerAd ⟨ha.mem, lie_self a⟩) (ha.kerAd_le_centralizer le_rfl)

/-! ### Cartan subalgebras -/

theorem IsCartanIn.le (h𝔰 : L.IsCartanIn 𝔥 𝔰) : 𝔰 ≤ 𝔥 := h𝔰.inf_centralizer.ge.trans inf_le_left

theorem IsCartanIn.le_centralizer (h𝔰 : L.IsCartanIn 𝔥 𝔰) : 𝔰 ≤ 𝔰.centralizer :=
  h𝔰.inf_centralizer.ge.trans inf_le_right

theorem IsCartanIn.lie_eq_zero (h𝔰 : L.IsCartanIn 𝔥 𝔰) {s t : Fin n → K} (hs : s ∈ 𝔰)
    (ht : t ∈ 𝔰) : ⁅s, t⁆ = 0 :=
  h𝔰.le_centralizer hs t ht

/-- A Cartan subalgebra of `𝔥` is maximal among the commutative subspaces of `𝔥`. -/
theorem IsCartanIn.eq_of_le (h𝔰 : L.IsCartanIn 𝔥 𝔰) {V} (V_le : V ≤ 𝔥)
    (commute : V ≤ V.centralizer) (le : 𝔰 ≤ V) : 𝔰 = V :=
  le.antisymm <| (le_inf V_le (commute.trans (centralizer_antitone le))).trans_eq h𝔰.inf_centralizer

/-- If `a` normalises `𝔨`, the projection onto `𝔨` maps the centraliser of `a` to its centraliser in
`𝔨`. -/
theorem proj_mem_inf_kerAd (normal : a ∈ 𝔨.normalizer) (mem : x ∈ L.kerAd a) :
    L.proj 𝔨 *ᵥ x ∈ 𝔨 ⊓ L.kerAd a :=
  ⟨orthogonalProj_mem x, mem_kerAd.2 <| by
    rw [← orthogonalProj_ad_comm normal, mem_kerAd.1 mem, mulVec_zero]⟩

/-- A Cartan subalgebra of some `𝔥` has the same centraliser in `𝔤` as one of its elements. -/
theorem IsCartanIn.exists_kerAd_eq [CharZero K] (h𝔰 : L.IsCartanIn 𝔥 𝔰) :
    ∃ x ∈ 𝔰, L.kerAd x = 𝔰.centralizer := by
  -- Take `x` regular in `𝔰`. Its centraliser in `𝔰` is `𝔰`, which is commutative.
  obtain ⟨x, hx, largest⟩ := L.exists_isMaxOn_minpolyDegree 𝔰
  have regular : L.IsRegularIn 𝔰 x := ⟨hx, largest, h𝔰.isSemisimple x hx⟩
  have commute : 𝔰 ≤ L.kerAd x := fun _ ↦ h𝔰.lie_eq_zero hx
  exact ⟨x, hx, by rw [← regular.centralizer_inf_kerAd, inf_of_le_left commute]⟩

/-- A Cartan subalgebra remains one after extension of scalars. -/
theorem IsCartanIn.piBaseChange [CharZero K] {F : Type} [Field F] [CharZero F] [Algebra F K]
    {U V : Submodule F (Fin n → F)} (h𝔰 : L.IsCartanIn U V) :
    L.IsCartanIn (U.piBaseChange K) (V.piBaseChange K) := by
  -- The extension of `V` is spanned by the elements of `V`, which stay semisimple.
  refine .of_span rfl ?_
    (Set.forall_mem_image.2 fun x hx ↦ isSemisimple_ad_comp _ (h𝔰.isSemisimple x hx))
  rw [centralizer_piBaseChange, ← Submodule.piBaseChange_inf, h𝔰.inf_centralizer]

end LieLattice

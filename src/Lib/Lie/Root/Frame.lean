import Lib.Lie.Subalgebra.Cartan
import Lib.Lie.Subalgebra.Retract
import Lib.Chevalley.RootSystem.Subalgebra

/-!
# Frames: Chevalley bases of subalgebras

This file transfers the root theory of split Lie algebras to the semisimple subalgebras of a given
Lie algebra. Let `L` be a Lie lattice (a Lie algebra structure on `ℤⁿ`), `𝔤` its Lie algebra over a
field `K`, and `𝔥 ≤ 𝔤`. A frame of `𝔥` (`Frame`) is an isomorphism onto `𝔥` from the Lie algebra of
a Chevalley lattice, a split semisimple Lie algebra over `ℤ` with a Chevalley basis (with
fundamental coweights in place of the simple coroots). It chooses a
Cartan subalgebra, simple roots and root vectors. An elementary automorphism of `𝔥` is a product of
automorphisms `exp (ad y)` of `𝔤` with `y ∈ 𝔥` and `ad y` nilpotent.

Let `K` have characteristic zero. A coweight acts diagonally in a frame, so its eigenspaces in `𝔥`
are read off the coordinates (`Frame.mulVec_mem_degrees_iff`). The two conjugacy theorems of split
Lie algebras carry over: an element of `𝔥` that has the same brackets with `𝔥` as a grading of `𝔤`
is conjugate to a coweight (`Frame.exists_eq_conj_coweight`), and, if `K` is algebraically closed,
every semisimple element that normalises `𝔥` commutes with a conjugate of the Cartan subalgebra
(`Frame.exists_conj_cartan_le_kerAd`). A Cartan subalgebra is the centraliser in `𝔥` of one of its
elements, so over such a field each comes from a frame (`IsCartanIn.exists_cartan_eq`), and any two
are conjugate (`IsCartanIn.exists_map_eq`). The later files on roots and on inner automorphisms work
with frames.

Reference: Humphreys, Introduction to Lie Algebras and Representation Theory, 1972 (root space
decomposition); Chevalley, Sur certains groupes simples, 1955, §I, Thm 1 (Chevalley basis, over ℂ).
-/

open Matrix Module Submodule

noncomputable section

namespace LieLattice

variable {n : ℕ} (L : LieLattice n) (K : Type) [Field K]

/-- A frame of the subalgebra `𝔥`, by default `𝔤`: an isomorphism `φ` onto `𝔥` from the Lie algebra
over `K` of a Chevalley lattice `H` of dimension `m`. The columns of `φ` are a Chevalley basis of
`𝔥`, so a frame chooses a Cartan subalgebra, simple roots and root vectors. -/
structure Frame (𝔥 : Submodule K (Fin n → K) := ⊤) (m : ℕ := n) where
  /-- The split semisimple Lie algebra over `ℤ` with its Chevalley basis. -/
  H : ChevalleyLattice m
  /-- The matrix of the embedding. Its column `i` is a root vector if the weight `H.wt i` is
  nonzero, and a fundamental coweight otherwise. -/
  φ : Matrix (Fin n) (Fin m) K
  /-- The embedding preserves brackets. -/
  isHom : H.IsHom L φ
  injective : Function.Injective φ.mulVec
  /-- The image of the embedding is `𝔥`. -/
  range_eq : φ.mulVecLin.range = 𝔥

variable {L K} {m : ℕ} {𝔥 𝔰 V : Submodule K (Fin n → K)} {s x y : Fin n → K} {g : GL (Fin n) K}

namespace Frame

variable (F : L.Frame K 𝔥 m)

/-- The Cartan subalgebra of the frame: the span of its basis vectors of weight zero. -/
def cartan : Submodule K (Fin n → K) := (F.H.weightSpace K {0}).map F.φ.mulVecLin

/-- The coweight `ν` as an element of `𝔤`: the element of the Cartan subalgebra on which the simple
roots take the integer values `ν`. -/
def coweight : (Fin F.H.rank → ℤ) →+ (Fin n → K) :=
  F.φ.mulVecLin.toAddMonoidHom.comp (F.H.coweight K)

variable {F} {i : Fin m} {ν : Fin F.H.rank → ℤ}

/-! ### Weight vectors -/

/-- The image of `a` is the combination of the basis vectors with coefficients `a`. -/
theorem mulVec_eq_sum (a : Fin m → K) : F.φ *ᵥ a = ∑ k, a k • F.φ.col k :=
  (Matrix.mulVec_eq_sum ..).trans (by simp [col])

/-- The dimension of a subalgebra with a frame is at most that of `𝔤`. -/
theorem dim_le (F : L.Frame K 𝔥 m) : m ≤ n := by
  simpa using F.φ.mulVecLin.finrank_le_finrank_of_injective F.injective

/-- The embedding takes values in `𝔥`. -/
theorem mulVec_mem (a : Fin m → K) : F.φ *ᵥ a ∈ 𝔥 := F.range_eq.le ⟨a, rfl⟩

/-- The basis vectors lie in `𝔥`. -/
theorem col_mem_range (i : Fin m) : F.φ.col i ∈ 𝔥 := mulVec_single_one F.φ i ▸ F.mulVec_mem _

/-- The basis vectors are nonzero. -/
theorem col_ne_zero (i : Fin m) : F.φ.col i ≠ 0 := (mulVec_injective_iff.1 F.injective).ne_zero i

/-- A subspace contains `𝔥` if and only if it contains the basis vectors of the frame. -/
theorem le_iff : 𝔥 ≤ V ↔ ∀ i, F.φ.col i ∈ V := by
  simp [← congr($F.range_eq ≤ V), range_mulVecLin, Submodule.span_le, Set.range_subset_iff]

/-- A subspace contains the image of `a` if it contains the basis vectors that occur in it. -/
theorem mulVec_mem_of_col_mem {a} (mem : ∀ i, a i ≠ 0 → F.φ.col i ∈ V) : F.φ *ᵥ a ∈ V := by
  refine mulVec_eq_sum a ▸ sum_mem fun i _ ↦ ?_
  obtain zero | ne := eq_or_ne (a i) 0
  · simp [zero]
  · exact V.smul_mem _ (mem i ne)

/-- A basis vector lies in the Cartan subalgebra if and only if its weight is zero. -/
theorem col_mem_cartan_iff : F.φ.col i ∈ F.cartan ↔ F.H.wt i = 0 := by
  rw [← mulVec_single_one F.φ]
  refine F.injective.mem_set_image.trans ?_
  simp [F.H.mem_weightSpace_iff, Pi.single_apply, not_imp_not]

/-! ### Coweights -/

/-- A coweight of the frame is the image of the coweight of the Chevalley lattice. -/
theorem coweight_apply (ν : Fin F.H.rank → ℤ) : F.coweight ν = F.φ *ᵥ F.H.coweight K ν := rfl

/-- Coweights lie in the Cartan subalgebra. -/
theorem coweight_mem_cartan (ν : Fin F.H.rank → ℤ) : F.coweight ν ∈ F.cartan :=
  Submodule.mem_map_of_mem (F.H.coweight_mem_weightSpace_zero ν)

/-- A basis vector is an eigenvector of the coweight `ν`, with the pairing of its weight with `ν` as
eigenvalue. -/
theorem col_mem_degreePart : F.φ.col i ∈ L.degreePart (F.coweight ν) (F.H.degree ν i) := by
  simpa using! F.isHom.mulVec_mem_degrees (mem_degreePart.2 (F.H.coweight_lie_single ν i))

/-- On `𝔥` the map `ad ν` of a coweight is diagonalisable with integer eigenvalues. -/
theorem le_degrees_coweight (ν : Fin F.H.rank → ℤ) : 𝔥 ≤ L.degrees (F.coweight ν) .univ :=
  F.le_iff.2 fun _ ↦ mem_degrees_of_subset col_mem_degreePart

/-- The coweight `ν` multiplies a basis vector by its degree, the pairing of its weight with `ν`. -/
theorem coweight_lie_col (ν : Fin F.H.rank → ℤ) (i : Fin m) :
    ⁅F.coweight ν, F.φ.col i⁆ = (F.H.degree ν i : K) • F.φ.col i :=
  mem_degreePart.1 col_mem_degreePart

/-- The bracket of the vectors of opposite roots is the coroot; for weight zero both sides
vanish. -/
theorem col_lie_opposite (i : Fin m) :
    ⁅F.φ.col i, F.φ.col (F.H.oppositeRoot i)⁆ = F.coweight (F.H.coroot i) := by
  simp only [coweight_apply, ← F.H.single_lie_opposite, F.isHom.mulVec_lie, mulVec_single_one]

/-- The coroot `h` of a root is a neutral element for the root vector `e`: it lies in the image of
`ad e`, and `[h, e] = 2 e`. -/
theorem isNeutral_coroot (root : F.H.wt i ≠ 0) :
    L.IsNeutral (F.φ.col i) (F.coweight (F.H.coroot i)) :=
  ⟨⟨_, col_lie_opposite i⟩, by simp [coweight_lie_col, F.H.degree_coroot_self root]⟩

/-- An automorphism `g` that preserves `𝔥` acts in the coordinates of the frame as an automorphism
`g'`: `g φ = φ g'`. -/
theorem exists_mem_autGroup_restrict (F : L.Frame K 𝔥 m) (hg : g ∈ L.autGroup K)
    (stable : ∀ x ∈ 𝔥, g.1 *ᵥ x ∈ 𝔥) : ∃ g' ∈ F.H.autGroup K, g.1 * F.φ = F.φ * g'.1 := by
  obtain ⟨C, eq⟩ : ∃ C, F.φ * C = g.1 * F.φ := exists_mul_eq_of_range_mulVecLin_le <| by
    rwa [mulVecLin_mul, LinearMap.range_comp, map_le_iff_le_comap, F.range_eq]
  have acts (x) : F.φ *ᵥ C *ᵥ x = g.1 *ᵥ F.φ *ᵥ x := by rw [mulVec_mulVec, mulVec_mulVec, eq]
  obtain ⟨g', rfl⟩ : IsUnit C := mulVec_injective_iff_isUnit.1 fun x y same ↦
    F.injective (mulVec_injective_iff_isUnit.2 g.isUnit (by rw [← acts, ← acts, same]))
  refine ⟨g', isHom_iff_mulVec.2 fun x y ↦ F.injective ?_, eq.symm⟩
  have aut : L.IsHom L g.1 := hg
  simp only [acts, F.isHom.mulVec_lie, aut.mulVec_lie]

/-- If `x` acts on `𝔥` as the coweight `η`, the basis vectors of the frame have the degrees of
`η`. -/
theorem col_mem_degreePart_of_sub_mem {η}
    (acts : x - F.coweight η ∈ 𝔥.centralizer) (i) : F.φ.col i ∈ L.degreePart x (F.H.degree η i) :=
  mem_degreePart.2 <| (lie_eq_of_sub_mem_centralizer acts (F.col_mem_range i)).trans
    (F.coweight_lie_col η i)

variable [CharZero K]

/-- A coroot acts diagonalisably on `𝔤`, with integer eigenvalues between `-n` and `n`. -/
theorem isBoundedGrading_coroot (i : Fin m) : L.IsBoundedGrading n (F.coweight (F.H.coroot i)) := by
  -- The coroot is zero, or neutral for its root vector.
  obtain zero | root := eq_or_ne (F.H.wt i) 0
  · exact IsNeutral.isBoundedGrading (e := 0) (by constructor <;> simp [F.H.coroot_eq_zero zero])
  · exact (isNeutral_coroot root).isBoundedGrading

/-- A subalgebra that has a frame is semisimple. -/
theorem isSemisimpleSubalgebra (F : L.Frame K 𝔥 m) : L.IsSemisimpleSubalgebra 𝔥 := by
  simpa only [Submodule.map_top, F.range_eq] using
    F.H.isKilling.isSemisimpleSubalgebra_top.map F.isHom

/-- The conjugate of a frame of `𝔥` by an elementary automorphism of `𝔥`. -/
abbrev conj (hg : g ∈ L.elementaryGroup 𝔥) : L.Frame K 𝔥 m :=
  { F with
    φ := g.1 * F.φ
    isHom := IsHom.mul (elementaryGroup_le_autGroup hg) F.isHom
    injective := by
      simpa [Function.comp_def] using (mulVec_injective_of_isUnit g.isUnit).comp F.injective
    range_eq := by
      rw [mulVecLin_mul, LinearMap.range_comp, F.range_eq,
        map_eq_of_mem_elementaryGroup hg F.isSemisimpleSubalgebra.ad_mem] }

/-- The embedding has a left inverse `π` that gives the coordinates of the orthogonal projection
onto `𝔥` for the Killing form. -/
theorem exists_isRetract (F : L.Frame K 𝔥 m) : ∃ π, L.IsRetract 𝔥 F.H.toLieLattice π F.φ := by
  have perfect := F.isSemisimpleSubalgebra.nondegenerate
  obtain ⟨π, eq⟩ :=
    exists_mul_eq_of_range_mulVecLin_le (perfect.range_orthogonalProj.trans F.range_eq.symm).le
  refine ⟨π, F.isSemisimpleSubalgebra, F.isHom, ext_iff_mulVec.2 fun x ↦ F.injective ?_, eq⟩
  rw [← mulVec_mulVec, mulVec_mulVec _ F.φ, eq, one_mulVec]
  exact perfect.orthogonalProj_eq_self_iff.2 (F.mulVec_mem x)

/-- A grading of `𝔥` is a grading in the Chevalley basis. Let `ad x` be diagonalisable on `𝔥` with
eigenvalues in the set `S` of integers, and let `x - φ a` centralise `𝔥`, for an element `a` of the
Lie algebra of the Chevalley lattice `F.H`. Then `ad a` is diagonalisable with eigenvalues in
`S`. -/
theorem isGradingElement_of_sub_mem_centralizer {S a} (graded : 𝔥 ≤ L.degrees x S)
    (acts : x - F.φ *ᵥ a ∈ 𝔥.centralizer) : F.H.IsGradingElement a S := by
  -- The left inverse `π` of the embedding takes `x` to `a`, so it preserves degrees.
  obtain ⟨π, retract⟩ := F.exists_isRetract
  have normal : x ∈ 𝔥.normalizer :=
    mem_transporter_of_sub_mem_centralizer acts le_rfl (retract.ad_mem _ (F.mulVec_mem a))
  have image : π *ᵥ x = a := by
    simpa only [mulVec_sub, retract.mulVec_mulVec_eq, sub_eq_zero] using retract.mulVec_eq_zero acts
  have intertwines : π * L.ad K x = F.H.ad K a * π :=
    ext_iff_mulVec.2 fun z ↦ by simpa [← mulVec_mulVec, image] using retract.mulVec_lie normal z
  exact top_unique fun v _ ↦
    retract.mulVec_mulVec_eq v ▸ mulVec_mem_degrees intertwines (graded (F.mulVec_mem v))

/-- An element `s` of the Cartan subalgebra is a coweight if `ad s` is diagonalisable on `𝔥` with
integer eigenvalues. -/
theorem exists_eq_coweight_of_le_degrees {S} (mem : s ∈ F.cartan) (graded : 𝔥 ≤ L.degrees s S) :
    ∃ ν, s = F.coweight ν := by
  obtain ⟨t, ht, rfl : F.φ *ᵥ t = s⟩ := mem
  have grading : F.H.IsGradingElement t S :=
    F.isGradingElement_of_sub_mem_centralizer graded (by simp)
  obtain ⟨ν, rfl⟩ := F.H.exists_eq_coweight ht grading
  exact ⟨ν, rfl⟩

/-- A grading of `𝔤` that lies in the Cartan subalgebra is a coweight. -/
theorem exists_eq_coweight {S} (mem : s ∈ F.cartan) (grading : L.IsGradingElement s S) :
    ∃ ν, s = F.coweight ν :=
  exists_eq_coweight_of_le_degrees mem (le_top.trans grading.ge)

/-- The coroots span the Cartan subalgebra. -/
theorem cartan_eq_span : F.cartan = span K (.range fun i ↦ F.coweight (F.H.coroot i)) := by
  rw [cartan, F.H.isLargeCharacteristic_of_charZero.weightSpace_zero_eq_span, map_span,
    ← Set.range_comp]
  rfl

/-- A subspace that contains all coroots contains the Cartan subalgebra. -/
theorem cartan_le_of_coroot (mem : ∀ i, F.coweight (F.H.coroot i) ∈ V) : F.cartan ≤ V :=
  cartan_eq_span.trans_le (span_le.2 (Set.range_subset_iff.2 mem))

/-- Distinct integer vectors give distinct coweights. -/
theorem coweight_injective : Function.Injective F.coweight :=
  F.injective.comp F.H.coweight_injective

/-- If a grading with degrees at most `c` acts on `𝔥` as the coweight `η`, then all roots are at
most `c` in absolute value on `η`. For `c = 1` this says that `η` is minuscule. -/
theorem abs_degree_le {c η} (graded : L.IsBoundedGrading c x)
    (acts : x - F.coweight η ∈ 𝔥.centralizer) (i) : |F.H.degree η i| ≤ c :=
  abs_le.2 (graded.mem_of_mem_degreePart (F.col_ne_zero i) (F.col_mem_degreePart_of_sub_mem acts i))

/-- In the basis of the frame, the projection onto the eigenspace of the coweight `η` for `j` sets
to zero the coordinates whose degree is not `j`, and leaves the others unchanged. -/
theorem degreeProj_mulVec (η) (j : ℤ) (a : Fin m → K) : L.degreeProj (F.coweight η) j *ᵥ F.φ *ᵥ a =
    F.φ *ᵥ fun i ↦ if F.H.degree η i = j then a i else 0 := by
  simp [F.mulVec_eq_sum, mulVec_sum, mulVec_smul,
    LieLattice.degreeProj_mulVec F.col_mem_degreePart, -mulVec_mulVec]

/-- If `x` acts on `𝔥` as the coweight `η`, an element of `𝔥` has the same components in the
eigenspaces of `ad x` and of `ad η`. -/
theorem degreeProj_mulVec_eq {η} (acts : x - F.coweight η ∈ 𝔥.centralizer) (hy : y ∈ 𝔥) (j : ℤ) :
    L.degreeProj x j *ᵥ y = L.degreeProj (F.coweight η) j *ᵥ y := by
  -- The basis vectors have the same degrees for both.
  obtain ⟨a, rfl : F.φ *ᵥ a = y⟩ := F.range_eq.ge hy
  simp [F.mulVec_eq_sum, mulVec_sum, mulVec_smul, -mulVec_mulVec,
    LieLattice.degreeProj_mulVec (F.col_mem_degreePart_of_sub_mem acts _),
    LieLattice.degreeProj_mulVec F.col_mem_degreePart]

/-- The image of `a` lies in the sum of the eigenspaces of the coweight `η` for the integers in `S`
if and only if the coordinates of `a` of other degrees vanish. -/
theorem mulVec_mem_degrees_iff {η S a} :
    F.φ *ᵥ a ∈ L.degrees (F.coweight η) S ↔ ∀ i, F.H.degree η i ∉ S → a i = 0 := by
  constructor
  · -- The projection onto the degree of `i` kills the image of `a` and keeps the coordinate `i`.
    intro mem i notMem
    have zero : L.degreeProj (F.coweight η) (F.H.degree η i) *ᵥ F.φ *ᵥ a = F.φ *ᵥ 0 :=
      (degreeProj_mulVec_eq_zero mem notMem).trans (mulVec_zero _).symm
    rw [F.degreeProj_mulVec] at zero
    simpa using congrFun (F.injective zero) i
  · -- The basis vectors that occur have degrees in `S`.
    refine fun zero ↦ mulVec_mem_of_col_mem fun i ne ↦ ?_
    have degree : F.H.degree η i ∈ S := by_contra (ne <| zero i ·)
    exact mem_degrees_of_subset F.col_mem_degreePart

/-- The part of `𝔥` with degrees in `S` for the coweight `η` is spanned by the basis vectors whose
weights pair with `η` to an element of `S`. -/
theorem inf_degrees_coweight (η S) :
    𝔥 ⊓ L.degrees (F.coweight η) S = (F.H.weightSpace K {α | α ⬝ᵥ η ∈ S}).map F.φ.mulVecLin := by
  have coordinates : (L.degrees (F.coweight η) S).comap F.φ.mulVecLin =
      F.H.weightSpace K {α | α ⬝ᵥ η ∈ S} := Submodule.ext fun _ ↦ mulVec_mem_degrees_iff
  rw [← coordinates, map_comap_eq, F.range_eq]

/-- A coweight is regular if and only if its centraliser in `𝔥` is the Cartan subalgebra of the
Chevalley basis `F`. -/
theorem isRegular_iff {η} : F.H.IsRegular η ↔ 𝔥 ⊓ L.kerAd (F.coweight η) = F.cartan := by
  have zero : L.kerAd (F.coweight η) = L.degreePart (F.coweight η) 0 :=
    Submodule.ext fun _ ↦ mem_degreePart_zero.symm
  rw [zero]
  constructor
  · -- The basis vectors of degree zero are those of weight zero.
    intro regular
    have weights : F.H.weightSpace K {α | α ⬝ᵥ η ∈ ({0} : Set ℤ)} = F.H.weightSpace K {0} :=
      le_antisymm (fun _ ha i root ↦ ha i (regular i root)) (F.H.weightSpace_mono (by simp))
    rw [inf_degrees_coweight, weights, cartan]
  · -- A root vector of degree zero would lie in the Cartan subalgebra.
    intro eq i root degree
    exact root (col_mem_cartan_iff.1 (eq.le ⟨col_mem_range i, degree ▸ col_mem_degreePart⟩))

/-- The span of the basis vectors of weight zero is a Cartan subalgebra of `𝔥`. -/
theorem isCartanIn : L.IsCartanIn 𝔥 F.cartan := by
  have commute : F.cartan ≤ F.cartan.centralizer :=
    (map_mono fun _ hx _ ↦ F.H.lie_eq_zero_of_mem_cartan hx).trans F.isHom.map_centralizer_le
  -- It is the centraliser in `𝔥` of one of its elements, the regular coweight `1`.
  have eq : 𝔥 ⊓ L.kerAd (F.coweight 1) = F.cartan := isRegular_iff.1 F.H.isRegular_one
  have self : 𝔥 ⊓ F.cartan.centralizer = F.cartan := le_antisymm
    ((inf_le_inf_left 𝔥 (centralizer_le_kerAd (coweight_mem_cartan 1))).trans_eq eq)
    (le_inf (eq.ge.trans inf_le_left) commute)
  -- The coroots span it, and they act diagonalisably.
  exact .of_span cartan_eq_span.symm self
    (Set.forall_mem_range.2 fun i ↦ (isBoundedGrading_coroot i).isSemisimple_ad)

/-- An element of the normaliser of `𝔥` acts on `𝔥` as an inner derivation: in the coordinates of
the frame, it acts as some `ad a`. -/
theorem exists_ad_mul_eq (normal : x ∈ 𝔥.normalizer) : ∃ a, L.ad K x * F.φ = F.φ * F.H.ad K a :=
  have ⟨π, retract⟩ := F.exists_isRetract
  ⟨π *ᵥ x, ext_iff_mulVec.2 fun z ↦ by simpa [← mulVec_mulVec] using retract.lie_mulVec normal z⟩

/-- Let `g` be a product of exponentials `exp (ad y)` of nilpotent elements `y` that normalise `𝔥`.
In the Chevalley basis `F` of `𝔥`, it acts as such a product `s` for the Lie algebra of `F.H`. -/
theorem exists_restrict_mem_elementaryGroup (hg : g ∈ L.elementaryGroup 𝔥.normalizer) :
    ∃ s ∈ F.H.elementaryGroup (R := K) ⊤, g.1 * F.φ = F.φ * s.1 := by
  refine elementaryGroup_induction (fun x hx nilpotent ↦ ?_) ⟨1, one_mem _, by simp⟩ ?_ hg
  · -- The `a` that acts as `x` is nilpotent too, as `φ` is injective. So `exp (ad a)` will do.
    obtain ⟨a, acts⟩ := F.exists_ad_mul_eq hx
    have nilpotent' : IsNilpotent (F.H.ad K a) := nilpotent.imp fun N hN ↦
      ext_iff_mulVec.2 fun v ↦ F.injective (by simp [← pow_mul_eq_mul_pow_of_mul_eq_mul acts, hN])
    exact ⟨_, expAdUnit_mem_elementaryGroup mem_top,
      expAdUnit_mul_eq_mul nilpotent nilpotent' acts⟩
  · rintro g k ⟨s, s_mem, g_eq⟩ ⟨t, t_mem, k_eq⟩
    exact ⟨_, mul_mem s_mem t_mem, by simp [← Matrix.mul_assoc F.φ, ← g_eq, Matrix.mul_assoc, k_eq]⟩

/-- Conversely, each product of exponentials of nilpotent elements of the Lie algebra of `F.H` is
induced by an elementary automorphism of `𝔥`. -/
theorem exists_elementary {g' : GL (Fin m) K} (hg' : g' ∈ F.H.elementaryGroup ⊤) :
    ∃ g ∈ L.elementaryGroup 𝔥, g.1 * F.φ = F.φ * g'.1 := by
  simpa only [Submodule.map_top, F.range_eq] using
    F.isHom.exists_mem_elementaryGroup F.H.isKilling hg'

/-- Each element of the Weyl group is induced on the coweights by an elementary automorphism of
`𝔥`. -/
theorem exists_mem_elementaryGroup (w : F.H.weylGroup) :
    ∃ g ∈ L.elementaryGroup 𝔥, ∀ ν, g.1 *ᵥ F.coweight ν = F.coweight (w ν) := by
  -- Lift `w` to a product `s` of root elements in the Chevalley basis, and carry `s` along `φ`.
  have good : F.H.IsLargeCharacteristic K := F.H.isLargeCharacteristic_of_charZero
  obtain ⟨s, hs, induces : F.H.Induces s w⟩ := good.exists_induces_weylGroup w
  obtain ⟨g, hg, eq : g.1 * F.φ = F.φ * s.1⟩ := F.exists_elementary hs
  refine ⟨g, hg, fun ν ↦ ?_⟩
  rw [coweight_apply, mulVec_mulVec, eq, ← mulVec_mulVec, induces.mulVec_coweight good,
    coweight_apply]

/-- **Conjugacy of gradings.** Let `ad x` be diagonalisable on `𝔤` with integer eigenvalues. An
element `s` of `𝔥` that has the same brackets with `𝔥` as `x` is a coweight of the conjugate of the
frame by some elementary automorphism of `𝔥`. -/
theorem exists_eq_conj_coweight {S} (mem : s ∈ 𝔥) (grading : L.IsGradingElement x S)
    (acts : x - s ∈ 𝔥.centralizer) :
    ∃ g, ∃ hg : g ∈ L.elementaryGroup 𝔥, ∃ η, s = (F.conj hg).coweight η := by
  -- Its coordinates `a` are a grading, so the image of a coweight under some `g'`. Lift `g'`.
  obtain ⟨a, rfl : F.φ *ᵥ a = s⟩ := F.range_eq.ge mem
  have graded : F.H.IsGradingElement a S :=
    F.isGradingElement_of_sub_mem_centralizer (le_top.trans grading.ge) acts
  obtain ⟨g', hg', η, rfl : g'.1 *ᵥ F.H.coweight K η = a⟩ := F.H.exists_mulVec_coweight_eq graded
  obtain ⟨g, hg, lifts : g.1 * F.φ = F.φ * g'.1⟩ := F.exists_elementary hg'
  exact ⟨g, hg, η, by simp [coweight_apply, lifts]⟩

variable [IsAlgClosed K]

/-- Over an algebraically closed field of characteristic zero, let `F` be a Chevalley basis of `𝔥`
and `x` a semisimple element that normalises `𝔥`. Some product `g` of exponentials of nilpotent
elements of `𝔥` carries the Cartan subalgebra of `F` into the centraliser of `x`. -/
theorem exists_conj_cartan_le_kerAd (normal : x ∈ 𝔥.normalizer)
    (semisimple : Module.End.IsSemisimple (L.ad K x).mulVecLin) :
    ∃ g, ∃ hg : g ∈ L.elementaryGroup 𝔥, (F.conj hg).cartan ≤ L.kerAd x := by
  -- It acts as a semisimple `a`, which commutes with the image of the Cartan subalgebra under some
  -- `s`. Lift `s`.
  obtain ⟨a, acts⟩ := F.exists_ad_mul_eq normal
  obtain ⟨s, hs, zero : ∀ t ∈ F.H.weightSpace K {0}, F.H.ad K a *ᵥ s.1 *ᵥ t = 0⟩ :=
    F.H.exists_lie_mulVec_eq_zero_of_isSemisimple
      (isSemisimple_of_mul_eq_mul F.injective acts semisimple)
  obtain ⟨g, hg, lifts⟩ := F.exists_elementary hs
  refine ⟨g, hg, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  calc L.ad K x *ᵥ (g.1 * F.φ) *ᵥ t = F.φ *ᵥ F.H.ad K a *ᵥ s.1 *ᵥ t := by
        simp only [lifts, mulVec_mulVec, ← Matrix.mul_assoc, acts]
    _ = 0 := by rw [zero t ht, mulVec_zero]

/-- Over an algebraically closed field of characteristic zero, every Cartan subalgebra of `𝔥` is
that of a conjugate of the frame. -/
theorem exists_conj_cartan_eq (h𝔰 : L.IsCartanIn 𝔥 𝔰) :
    ∃ g, ∃ hg : g ∈ L.elementaryGroup 𝔥, (F.conj hg).cartan = 𝔰 := by
  -- Its centraliser is that of one element `x`, and this holds a conjugate Cartan subalgebra.
  obtain ⟨x, hx, eq : L.kerAd x = 𝔰.centralizer⟩ := h𝔰.exists_kerAd_eq
  obtain ⟨g, hg, central⟩ := F.exists_conj_cartan_le_kerAd
    (F.isSemisimpleSubalgebra.ad_mem x (h𝔰.le hx)) (h𝔰.isSemisimple x hx)
  have le : (F.conj hg).cartan ≤ 𝔰 :=
    (le_inf isCartanIn.le (central.trans_eq eq)).trans_eq h𝔰.inf_centralizer
  exact ⟨g, hg, isCartanIn.eq_of_le h𝔰.le h𝔰.le_centralizer le⟩

end Frame

/-! ### Frames of the whole algebra -/

/-- The frame of `𝔤` given by an isomorphism `P` from the Lie algebra of a Chevalley lattice. -/
abbrev IsHom.frame {H : ChevalleyLattice n} {P : GL (Fin n) K} (hom : H.IsHom L P.1) :
    L.Frame K :=
  ⟨H, P.1, hom, mulVec_injective_of_isUnit P.isUnit,
    P.1.mulVecLin.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 P.isUnit)⟩

/-- The matrix of a frame of `𝔤` as an invertible matrix: the change of basis from the Chevalley
basis to the standard basis. -/
@[reducible] def Frame.P (F : L.Frame K) : GL (Fin n) K :=
  { (mulVec_injective_iff_isUnit.1 F.injective).unit with val := F.φ }

/-- A coweight `ν` of a frame of `𝔤` is a grading: `ad ν` is diagonalisable with integer
eigenvalues. -/
theorem Frame.isGradingElement_coweight {F : L.Frame K} (ν : Fin F.H.rank → ℤ) :
    L.IsGradingElement (F.coweight ν) :=
  top_unique (le_degrees_coweight ν)

variable [CharZero K]

/-- In the basis of a frame of `𝔤`, the cocharacter of the grading by a coweight `ν` is the
cocharacter `ν` of the split torus. -/
theorem Frame.gradingCocharacter_coweight {F : L.Frame K} (ν : Fin F.H.rank → ℤ) (u : Kˣ) :
    L.gradingCocharacter (F.coweight ν) u = F.P * F.H.cocharacter ν u * F.P⁻¹ := by
  -- Both sides multiply the basis vector `i` by the power of `u` given by its degree.
  have scaled (i) : (L.gradingCocharacter (F.coweight ν) u).1 *ᵥ F.P.1.col i =
      u.1 ^ F.H.degree ν i • F.P.1.col i :=
    gradingCocharacter_mulVec (isGradingElement_coweight ν) col_mem_degreePart
  exact Units.ext
    ((eq_conjDiagonal scaled).trans (by simp [conjDiagonal_apply, F.H.val_cocharacter]))

/-! ### Existence of frames -/

variable [IsAlgClosed K]

/-- Over an algebraically closed field of characteristic zero, a semisimple subalgebra of dimension
`m` has a frame, that is, a Chevalley basis. This is Chevalley's theorem. Here and in
`IsCartanIn.exists_cartan_eq`, `m` is `finrank K 𝔥` unless the argument `rank` is given. -/
theorem IsSemisimpleSubalgebra.nonempty_frame (h𝔥 : L.IsSemisimpleSubalgebra 𝔥)
    (rank : finrank K 𝔥 = m := by rfl) : Nonempty (L.Frame K 𝔥 m) := by
  -- Let `e` be an isomorphism onto `𝔥` from the Lie algebra of a Chevalley lattice, `f` the map
  -- to `𝔤`, and `φ` its matrix.
  have := h𝔥.isKilling
  obtain ⟨H, ⟨e⟩⟩ :=
    LieAlgebra.IsKilling.exists_chevalleyLattice K h𝔥.ad_mem.toLieSubalgebra rank
  let f := h𝔥.ad_mem.toLieSubalgebra.incl.comp e.toLieHom
  let φ := LinearMap.toMatrix' f.toLinearMap
  have φ_eq : φ.mulVec = f := funext fun x ↦ by simp [φ]
  have hom : H.IsHom L φ := isHom_iff_mulVec.2 (by simp [φ_eq])
  have injective : Function.Injective φ.mulVec := φ_eq ▸ Subtype.val_injective.comp e.injective
  have range_eq : φ.mulVecLin.range = 𝔥 := by
    rw [← toLin'_apply', toLin'_toMatrix']
    exact (e.toLinearEquiv.range_comp _).trans 𝔥.range_subtype
  exact ⟨H, φ, hom, injective, range_eq⟩

/-- Over an algebraically closed field of characteristic zero, let `ad x` be diagonalisable on `𝔤`
with integer eigenvalues. An element `s` of the semisimple subalgebra `𝔥` that has the same brackets
with `𝔥` as `x` is a coweight of some frame. -/
theorem IsSemisimpleSubalgebra.exists_eq_coweight (h𝔥 : L.IsSemisimpleSubalgebra 𝔥) {S s}
    (mem : s ∈ 𝔥) (grading : L.IsGradingElement x S) (acts : x - s ∈ 𝔥.centralizer := by simp) :
    ∃ F : L.Frame K 𝔥 (finrank K 𝔥), ∃ η, s = F.coweight η :=
  have ⟨F⟩ := h𝔥.nonempty_frame
  have ⟨_, hg, eq⟩ := F.exists_eq_conj_coweight mem grading acts
  ⟨F.conj hg, eq⟩

/-- Over an algebraically closed field of characteristic zero, a semisimple element that normalises
the semisimple subalgebra `𝔥` commutes with a Cartan subalgebra of `𝔥`, that of some frame. -/
theorem IsSemisimpleSubalgebra.exists_mem_centralizer_cartan (h𝔥 : L.IsSemisimpleSubalgebra 𝔥)
    (normal : x ∈ 𝔥.normalizer) (semisimple : Module.End.IsSemisimple (L.ad K x).mulVecLin) :
    ∃ F : L.Frame K 𝔥 (finrank K 𝔥), x ∈ F.cartan.centralizer :=
  have ⟨F⟩ := h𝔥.nonempty_frame
  have ⟨_, hg, central⟩ := F.exists_conj_cartan_le_kerAd normal semisimple
  ⟨F.conj hg, central⟩

/-- Over an algebraically closed field of characteristic zero, a semisimple element of a semisimple
subalgebra lies in the Cartan subalgebra of some frame. -/
theorem IsSemisimpleSubalgebra.exists_mem_cartan (h𝔥 : L.IsSemisimpleSubalgebra 𝔥)
    (mem : x ∈ 𝔥) (semisimple : Module.End.IsSemisimple (L.ad K x).mulVecLin) :
    ∃ F : L.Frame K 𝔥 (finrank K 𝔥), x ∈ F.cartan :=
  have ⟨F, central⟩ := h𝔥.exists_mem_centralizer_cartan (h𝔥.ad_mem x mem) semisimple
  ⟨F, F.isCartanIn.inf_centralizer.le ⟨mem, central⟩⟩

/-- Over an algebraically closed field of characteristic zero, every Cartan subalgebra of a
semisimple subalgebra `𝔥` is the Cartan subalgebra of a frame of `𝔥`. -/
theorem IsCartanIn.exists_cartan_eq (h𝔰 : L.IsCartanIn 𝔥 𝔰) (h𝔥 : L.IsSemisimpleSubalgebra 𝔥)
    (rank : finrank K 𝔥 = m := by rfl) : ∃ F : L.Frame K 𝔥 m, F.cartan = 𝔰 :=
  have ⟨F⟩ := h𝔥.nonempty_frame rank
  have ⟨_, hg, eq⟩ := F.exists_conj_cartan_eq h𝔰
  ⟨F.conj hg, eq⟩

/-- **Conjugacy of Cartan subalgebras.** Over an algebraically closed field of characteristic zero,
any two Cartan subalgebras of a semisimple subalgebra `𝔥` are conjugate under an elementary
automorphism of `𝔥`. -/
theorem IsCartanIn.exists_map_eq {𝔱} (h𝔰 : L.IsCartanIn 𝔥 𝔰) (h𝔱 : L.IsCartanIn 𝔥 𝔱)
    (h𝔥 : L.IsSemisimpleSubalgebra 𝔥) : ∃ g ∈ L.elementaryGroup 𝔥, 𝔰.map g.1.mulVecLin = 𝔱 := by
  obtain ⟨F, rfl⟩ := h𝔰.exists_cartan_eq h𝔥
  obtain ⟨g, hg, rfl⟩ := F.exists_conj_cartan_eq h𝔱
  exact ⟨g, hg, by simp [Frame.cartan, Submodule.map_comp]⟩

/-- Over an algebraically closed field of characteristic zero, an elementary automorphism of the
semisimple subalgebra `𝔥` maps a given semisimple element of `𝔥` into a given Cartan subalgebra `𝔰`
of `𝔥`. -/
theorem IsCartanIn.exists_mulVec_mem (h𝔰 : L.IsCartanIn 𝔥 𝔰) (h𝔥 : L.IsSemisimpleSubalgebra 𝔥)
    (mem : x ∈ 𝔥) (semisimple : Module.End.IsSemisimple (L.ad K x).mulVecLin) :
    ∃ g ∈ L.elementaryGroup 𝔥, g.1 *ᵥ x ∈ 𝔰 := by
  -- The element lies in the Cartan subalgebra of some frame, and a conjugate of this is `𝔰`.
  obtain ⟨F, toral⟩ := h𝔥.exists_mem_cartan mem semisimple
  obtain ⟨g, hg, rfl⟩ := F.isCartanIn.exists_map_eq h𝔰 h𝔥
  exact ⟨g, hg, x, toral, rfl⟩

/-- Over an algebraically closed field of characteristic zero, let a semisimple element `a`
normalise the semisimple subalgebra `𝔥`. If its centraliser in `𝔥` is commutative, it is a Cartan
subalgebra of `𝔥`. -/
theorem IsSemisimpleSubalgebra.isCartanIn_inf_ker (h𝔥 : L.IsSemisimpleSubalgebra 𝔥) {a : Fin n → K}
    (semisimple : Module.End.IsSemisimple (L.ad K a).mulVecLin) (normal : a ∈ 𝔥.normalizer)
    (commute : 𝔥 ⊓ L.kerAd a ≤ (𝔥 ⊓ L.kerAd a).centralizer) : L.IsCartanIn 𝔥 (𝔥 ⊓ L.kerAd a) := by
  -- It contains a Cartan subalgebra, which is maximal commutative.
  obtain ⟨F, central⟩ := h𝔥.exists_mem_centralizer_cartan normal semisimple
  have eq : F.cartan = 𝔥 ⊓ L.kerAd a :=
    F.isCartanIn.eq_of_le inf_le_left commute (le_inf F.isCartanIn.le central)
  exact eq ▸ F.isCartanIn

/-- Let `K` be algebraically closed of characteristic zero. The centraliser of a regular element `x`
of `V` in a semisimple ideal `𝔥` of `V` is a Cartan subalgebra of `𝔥`. -/
theorem IsRegularIn.isCartanIn_of_isIdeal (regular : L.IsRegularIn V x)
    (h𝔥 : L.IsSemisimpleSubalgebra 𝔥) (ideal : 𝔥.IsIdeal V) : L.IsCartanIn 𝔥 (𝔥 ⊓ L.kerAd x) :=
  h𝔥.isCartanIn_inf_ker regular.isSemisimple (ideal.normalizes regular.mem)
    (inf_le_right.trans (regular.kerAd_le_centralizer ideal.le))

end LieLattice



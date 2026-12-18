import Lib.Chevalley.Building.Apartment
import Lib.Lie.Norm.TraceForm
import Lib.Lie.Root.RegularGrading

/-!
# An integral torus has an integral Chevalley basis

Classically, at a place of good reduction of a semisimple group with a split maximal torus, the Lie
algebra has an integral Chevalley basis. This file proves a form of this in residue characteristic
zero. `𝔤` is a Lie algebra on `ℤⁿ`, extended to an algebraically closed field `K` of characteristic
zero with a nonarchimedean absolute value `v`; norms are sup norms of coordinates, and *integral*
means of norm at most `1`. A *grading* is an `h ∈ 𝔤` such that `ad h` is diagonalisable with integer
eigenvalues, the *degrees*.

Let `(2 d)!` and the Killing discriminant be units, where `n < d`. Let the integral grading `h` with
degrees at most `d` normalise `V`, with a Cartan subalgebra `𝔱` as its centraliser there, and let
the Killing form be nondegenerate on `V` with an integral projection onto `V`. By duality all
gradings in `𝔱` are integral
(`HasGoodReductionUpTo.supNorm_le_one_of_isCartanIn`). Now let the residue characteristic be zero.
Again by duality, a Chevalley basis of `V` with integral coweights is moved to a basis of the
lattice of integral vectors in `V` by an element of the group `elementaryGroup V` that fixes the
coweights (`Frame.exists_supNorm_mulVec_eq`); the proof takes a point of the torus. Used in
`New.Period.Denominator.Torus.Existence` and `New.Period.Denominator.Envelope.ResidueCharZero`.

Reference: Bruhat–Tits, *Groupes réductifs sur un corps local I*, 1972; Tits, *Reductive groups over
local fields*, 1979, §3.6.1.
-/

open Matrix Submodule AbsoluteValue

namespace LieLattice

variable {n d m : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K]
  {V : Submodule K (Fin n → K)} {h : Fin n → K}

variable [IsAlgClosed K] {v : AbsoluteValue K ℝ} [Fact (IsNonarchimedean v)]

/-- **The gradings in an integral torus are integral.** Let `(2 d)!` and the Killing discriminant be
units, where `n < d`. Let the integral grading `h` with degrees at most `d` normalise `V`, with a
Cartan subalgebra as its centraliser in `V`. Let the Killing form be nondegenerate on `V` and the
Killing projection onto `V` be integral.
Then each grading `g` in this Cartan subalgebra is integral, however large its degrees are. -/
theorem HasGoodReductionUpTo.supNorm_le_one_of_isCartanIn (good : L.HasGoodReductionUpTo v d 1)
    (graded : L.IsBoundedGrading d h) (h_le : v.supNorm h ≤ 1)
    (regular : (L.killing K).NondegenerateOn V) (normal : h ∈ V.normalizer)
    (proj_le : v.matrixNorm (L.proj V) ≤ 1) (cartan : L.IsCartanIn V (V ⊓ L.kerAd h)) :
    ∀ g ∈ L.cocharacters (V ⊓ L.kerAd h), v.supNorm g ≤ 1 := by
  -- The projection onto the Cartan subalgebra is integral, so `g` is integral by duality.
  intro g ⟨mem, grading⟩
  have toral := good.isKilling.nondegenerateOn_inf_kerAd regular graded.isSemisimple_ad normal
  grw [good.supNorm_le_mul_supNorm_killing,
    grading.supNorm_killing_mulVec_le toral ⟨mem, cartan.le_centralizer mem⟩,
    good.matrixNorm_proj_inf_kerAd_le h_le graded regular normal, proj_le]
  simp

/-! From here on the residue characteristic is zero: the integers `k ≠ 0` are units (`unit`). -/

variable (unit : ∀ k : ℕ, k ≠ 0 → v k = 1)
include unit

omit [CharZero K] [IsAlgClosed K] [Fact (IsNonarchimedean v)] in
/-- A semisimple Lie lattice has good reduction in residue characteristic zero. -/
theorem IsKilling.hasGoodReductionUpTo_one (hL : L.IsKilling) (lt : n < d) :
    L.HasGoodReductionUpTo v d 1 :=
  ⟨lt, by rw [one_mul, unit _ (by positivity [hL.det_ne_zero])]⟩

namespace Frame

variable (G : L.Frame K V m)

/-- Let `𝔤` be semisimple and the residue characteristic zero. Let a regular coweight of a Chevalley
basis of `V` and the projection onto `V` be integral. Then all its coweights are integral. -/
theorem supNorm_coweight_le (hL : L.IsKilling) {η} (regular : G.H.IsRegular η)
    (η_le : v.supNorm (G.coweight η) ≤ 1) (proj_le : v.matrixNorm (L.proj V) ≤ 1) (ν) :
    v.supNorm (G.coweight ν) ≤ 1 := by
  -- The multiples of both coweights by the unit `M` are gradings of `𝔤`.
  set M := (9 * n).factorial
  obtain ⟨d, graded⟩ := (G.isGradingElement_factorial_smul η).exists_isBoundedGrading
  have norm_eq (x : Fin n → K) : v.supNorm (M • x) = v.supNorm x := by
    rw [← Nat.cast_smul_eq_nsmul K, supNorm_smul, unit _ (Nat.factorial_ne_zero _), one_mul]
  have eq : G.cartan = V ⊓ L.kerAd (M • G.coweight η) := by
    rw [← G.isRegular_iff.1 regular, ← Nat.cast_smul_eq_nsmul K]
    exact Submodule.ext (by simp [M, Nat.factorial_ne_zero])
  -- The second one lies in the centraliser of the first, so it is integral by duality.
  have hV := G.isSemisimpleSubalgebra
  have normal : M • G.coweight η ∈ V.normalizer := hV.ad_mem _ (nsmul_mem (G.mulVec_mem _) M)
  have mem : M • G.coweight ν ∈ L.cocharacters (V ⊓ L.kerAd (M • G.coweight η)) :=
    ⟨eq.le (nsmul_mem (G.coweight_mem_cartan ν) M), G.isGradingElement_factorial_smul ν⟩
  have good := hL.hasGoodReductionUpTo_one unit (d := n + 1 + d) (by omega)
  rw [← norm_eq] at η_le ⊢
  exact good.supNorm_le_one_of_isCartanIn (graded.mono le_add_self) η_le hV.nondegenerate normal
    proj_le (eq ▸ G.isCartanIn) _ mem

omit [IsAlgClosed K] in
/-- If the projection onto `V` and the matrix `φ` of the Chevalley basis of `V` are integral, then
`φ` is an isometry for the sup norms. -/
theorem supNorm_mulVec_eq (proj_le : v.matrixNorm (L.proj V) ≤ 1) (le : v.matrixNorm G.φ ≤ 1) (a) :
    v.supNorm (G.φ *ᵥ a) = v.supNorm a := by
  have upper (b) : v.supNorm (G.φ *ᵥ b) ≤ v.supNorm b := by
    simpa using supNorm_mulVec_le_of_le le b
  -- The Killing form of `V` is a trace on `V`. The projection `φ π` makes it a trace on `𝔤`.
  obtain ⟨π, retract⟩ := G.exists_isRetract
  have trace_eq (b) := calc a ⬝ᵥ G.H.killing K *ᵥ b
    _ = (G.φ * G.H.ad K a * G.H.ad K b * π).trace := by
      simp [dotProduct_killing_mulVec_eq_trace, trace_mul_comm _ π, ← Matrix.mul_assoc,
        retract.mul_eq_one]
    _ = (L.ad K (G.φ *ᵥ a) * L.ad K (G.φ *ᵥ b) * L.proj V).trace := by
      rw [G.isHom, Matrix.mul_assoc _ G.φ, G.isHom]
      simp only [Matrix.mul_assoc, retract.mul_eq_proj]
  have pairing (b) : v (a ⬝ᵥ G.H.killing K *ᵥ b) ≤ v.supNorm (G.φ *ᵥ a) * v.supNorm b := by
    grw [trace_eq, apply_trace_le_matrixNorm, matrixNorm_mul_le_mul le_rfl proj_le, mul_one,
      matrixNorm_mul_le_mul matrixNorm_ad_le (matrixNorm_ad_le.trans (upper b))]
  -- So `a` is bounded by duality for this form.
  have good := G.H.isKilling.hasGoodReductionUpTo_one unit m.lt_succ_self
  refine (upper a).antisymm ?_
  grw [good.supNorm_le_mul_supNorm_killing, one_mul,
    supNorm_killing_mulVec_le_of_abs_le supNorm_nonneg pairing]

variable (integral : ∀ ν, v.supNorm (G.coweight ν) ≤ 1)
include integral

omit [CharZero K] [IsAlgClosed K] in
/-- If the coweights are integral, so is the Killing pairing of opposite root vectors. -/
theorem abs_killing_opposite_le {i} (root : G.H.wt i ≠ 0) :
    v (G.φ.col (G.H.oppositeRoot i) ⬝ᵥ L.killing K *ᵥ G.φ.col i) ≤ 1 := by
  -- For the coroot `h = [e, f]` the number `B(h, h) = 2 B(f, e)` is integral.
  let h := G.coweight (G.H.coroot i)
  have square : v (h ⬝ᵥ L.killing K *ᵥ ⁅G.φ.col i, G.φ.col (G.H.oppositeRoot i)⁆) ≤ 1 := by
    grw [G.col_lie_opposite, abs_killing_le_supNorm, integral, integral, mul_one]
    exact supNorm_nonneg
  rw [← killing_assoc, (G.isNeutral_coroot root).ad_h_e, smul_dotProduct, killing_comm] at square
  simpa [show v 2 = 1 from unit 2 two_ne_zero] using square

/-- **An integral Chevalley basis.** Let the Killing form be nondegenerate and the residue
characteristic zero, and let the projection onto `V` and the coweights of the Chevalley basis `φ` of
`V` be integral. Then there is a `g` in the elementary group of `V` (`elementaryGroup`) that fixes
the coweights and makes `g φ` an isometry: its columns are a basis of the lattice of the integral
vectors in `V`. -/
theorem exists_supNorm_mulVec_eq (hL : L.IsKilling) (proj_le : v.matrixNorm (L.proj V) ≤ 1) :
    ∃ g, ∃ hg : g ∈ L.elementaryGroup V, (G.conj hg).coweight = G.coweight ∧
      ∀ a, v.supNorm ((G.conj hg).φ *ᵥ a) = v.supNorm a := by
  -- Let `M` be the lattice of the `a` with `φ a` integral, a Lie algebra over the valuation ring
  -- `O` that holds the coweights. A point of the torus carries the standard lattice into it, if
  -- for opposite root vectors `e`, `f` it holds some `u e` and `u⁻¹ f`.
  let O := v.valuationSubring Fact.out
  have hO : G.H.IsLargeCharacteristic O :=
    isUnit_iff_eq_one.2 (unit _ (Nat.factorial_ne_zero _))
  let M := O.preimageLattice G.φ
  have mem_iff {a} : a ∈ M ↔ v.supNorm (G.φ *ᵥ a) ≤ 1 := (supNorm_le_iff zero_le_one).symm
  let := G.H
  have bracket (a) (ha : a ∈ M) (b) (hb : b ∈ M) : ⁅a, b⁆ ∈ M := by
    grw [mem_iff, G.isHom.mulVec_lie, supNorm_lie_le, mem_iff.1 ha, mem_iff.1 hb, mul_one]
    exact supNorm_nonneg
  have hV := G.isSemisimpleSubalgebra
  have good := hL.hasGoodReductionUpTo_one unit n.lt_succ_self
  -- It does, as it contains its dual for the Killing form `β` of `𝔤`, which pairs opposite weights.
  let β := G.φᵀ * (L.killing K * G.φ)
  have dual (a) (small : ∀ b ∈ M, a ⬝ᵥ β *ᵥ b ∈ O) : a ∈ M := by
    -- It suffices that `φ a` pairs integrally with each unit vector, or with its projection `φ b`.
    grw [mem_iff, good.supNorm_le_mul_supNorm_killing, one_mul, supNorm_le_iff zero_le_one]
    intro k
    obtain ⟨b, eq : G.φ *ᵥ b = L.proj V *ᵥ Pi.single k 1⟩ := G.range_eq.ge (orthogonalProj_mem _)
    have b_mem : b ∈ M := by
      grw [mem_iff, eq, supNorm_mulVec_le_of_le proj_le, supNorm_single, map_one, mul_one]
    have pairing : a ⬝ᵥ β *ᵥ b = (L.killing K *ᵥ G.φ *ᵥ a) k := by
      simp only [β, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, eq]
      rw [hV.nondegenerate.dotProduct_orthogonalProj (G.mulVec_mem a), killing_comm,
        single_one_dotProduct]
    rw [← pairing]
    exact small b b_mem
  have orthogonal (i j) (ne : G.H.wt i + G.H.wt j ≠ 0) : β i j = 0 := by
    -- For some coweight `ν` the degrees of the columns `i` and `j` are not opposite.
    obtain ⟨ν, degree_ne⟩ : ∃ ν, G.H.degree ν i + G.H.degree ν j ≠ 0 := by
      obtain ⟨p, hp⟩ := Function.ne_iff.1 ne
      exact ⟨Pi.single p 1, by simpa [ChevalleyLattice.degree] using hp⟩
    exact killing_eq_zero_of_mem_degrees (G.col_mem_degreePart (ν := ν)) G.col_mem_degreePart
  have pair (i) (root : G.H.wt i ≠ 0) :
      ∃ u : Kˣ, Pi.single i u.1 ∈ M ∧ Pi.single (G.H.oppositeRoot i) u.1⁻¹ ∈ M :=
    hO.exists_single_mem (fun ν ↦ bracket _ (mem_iff.2 (integral ν))) dual orthogonal root
      (G.col_ne_zero i) (G.abs_killing_opposite_le unit integral root)
  obtain ⟨t, ht, col_mem⟩ : ∃ t ∈ G.H.torus K, ∀ i, t.1.col i ∈ M :=
    hO.exists_mem_torus_col_mem bracket pair
  -- So the basis `φ t` is integral. It has the same coweights.
  obtain ⟨g, hg, eq : (G.conj hg).φ = G.φ * t.1⟩ :=
    G.exists_elementary (G.H.torus_le_elementaryGroup ht)
  set G' := G.conj hg
  have same : G'.coweight = G.coweight := AddMonoidHom.ext fun ν ↦ by
    rw [coweight_apply, eq, ← mulVec_mulVec,
      (hO.map O.subtype).mulVec_eq_self_of_mem_torus ht (G.H.coweight_mem_weightSpace_zero ν)]
    rfl
  have col_le (i) : v.supNorm (G'.φ.col i) ≤ 1 := by
    rw [eq]
    exact mem_iff.1 (col_mem i)
  exact ⟨g, hg, same, G'.supNorm_mulVec_eq unit proj_le
    ((matrixNorm_le_iff zero_le_one).2 fun j i ↦ (le_supNorm j).trans (col_le i))⟩

end Frame

end LieLattice

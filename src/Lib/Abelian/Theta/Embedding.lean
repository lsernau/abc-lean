import Definitions.AbelianVariety.CanonicalHeight
import Lib.Abelian.Variety.ProjectiveCoordinates
import Lib.Height.Ratio
import Lib.Abelian.Galois.TorsionField
import Lib.Abelian.Analytic.Uniformization
import Lib.Abelian.Theta.Chart
import Lib.Abelian.Galois.Action
import Lib.Abelian.Points
import Lib.Abelian.Galois.Zarhin
import Lib.Polynomial.Multivariate.Descent
import Lib.Theta.LineBundle.Chow

/-!
# The theta functions of a projective embedding

This file translates the data of the Lang–Silverman inequality, an abelian variety `A` over a number
field `K ⊆ ℂ` with a projective embedding `c`, into the language of complex tori. By the theorem of
Appell and Humbert the embedding is given by theta functions `ϑ` on the torus `A(ℂ)`
(`c.toMorphism.theta`). Zarhin's trick attaches
to it the principally polarised torus `W = (A^∨)⁴ × A⁴`. The height of a rational point `P` under
`c` is the height of the vector `ϑ x` at any *logarithm* of `P`, that is, a real vector `x` with
`expRealCoord x = P.toComplex` (`Embedding.height_eq`).

The graph of a homomorphism `χ` from `A(ℂ)` to a torus such as `W` is algebraic, by Chow's theorem.
So `χ` is zero if it vanishes on a Zariski dense set of rational points (`eq_zero_of_dense`), and
hence if it kills the rational points that are images, under endomorphisms of the torus `A(ℂ)`, of
points of a set that generates `A` (`eq_zero_of_generates`). `New.Abelian.LangSilverman` uses these
facts to pass the inequality from `W` to `A`.

Reference: Mumford, *Abelian Varieties*, 1970, ch. I; Birkenhake, Lange, *Complex Abelian
Varieties*, 2nd ed., 2004, Thm 2.2.3.
-/

open Matrix NumberField Module Heisenberg ProfiniteInt SiegelSpace

noncomputable section

namespace AbelianVariety

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}

/-- Let `T` be a Zariski dense set of `K`-points of `A`, and `F` a polynomial with complex
coefficients in regular functions on an open set `U`. If `F` vanishes at the points of `T` in `U`,
then it vanishes at all complex points of `U`. -/
theorem eval_pointValue_eq_zero_of_dense {α : Type} {T : Set (A.points (RingHom.id K))}
    (dense : ∀ O : A.toOver.left.Opens, Nonempty O → ∃ P ∈ T, PointMem P O)
    {U : A.toOver.left.Opens} {s : α → A.toOver.left.presheaf.obj (.op U)} {F : MvPolynomial α ℂ}
    (zero : ∀ P ∈ T, PointMem P U → F.eval (algebraMap K ℂ ∘ pointValue P U ∘ s) = 0)
    {Q : A.points (algebraMap K ℂ)} (hQ : PointMem Q U) : F.eval (pointValue Q U ∘ s) = 0 := by
  -- Otherwise some `G` over `K` is not zero at `Q`, and vanishes at all rational zeros of `F`. The
  -- open set `G ≠ 0` contains `Q`, so it contains a point `P` of `T`.
  by_contra ne
  obtain ⟨G, -, G_ne, imp⟩ := MvPolynomial.exists_aeval_ne_zero_forall_eval_imp K ne
  have mem_iff {R : Type} [Field R] [Algebra K R] {P : A.points (algebraMap K R)}
      (hP : PointMem P U) : PointMem P (A.toOver.left.basicOpen (G.aeval s)) ↔
        G.aeval (pointValue P U ∘ s) ≠ 0 := by
    rw [pointMem_basicOpen, ← valueAlgHom_apply hP, MvPolynomial.comp_aeval_apply]
    simp [Function.comp_def]
  obtain ⟨P, hP, mem⟩ := dense _ ((mem_iff hQ).2 G_ne).nonempty
  have mem_U : PointMem P U := mem.mono (AlgebraicGeometry.Scheme.basicOpen_le ..)
  exact (mem_iff (R := K) mem_U).1 mem (imp _ (zero P hP mem_U))

/-- The point `exp x` has a logarithm that the integer matrix `χ` maps to an integer vector if and
only if `x` is one. -/
theorem expRealCoord_mem_map_iff {κ : Type} {χ : Matrix κ _ ℤ} {x} :
    A.expRealCoord x ∈ χ.torusKer.map A.expRealCoord ↔ x ∈ χ.torusKer :=
  SetLike.ext_iff.1
    (AddSubgroup.comap_map_eq_self (A.ker_expRealCoord.trans_le fun _ => mulVec_mem_intVectors χ)) x

end AbelianVariety

namespace AbelianVariety

open AlgebraicNumbers

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {A : AbelianVariety K} {m : ℕ}

/-- The inclusion `A(K) → A(ℂ)` of the rational points in the complex points. -/
def RationalPoint.toComplex : RationalPoint A →+ A.points (algebraMap K ℂ) :=
  A.pointsMap (algebraMap K ℂ) (RingHom.comp_id _)

/-- The automorphisms of `ℂ` over `K` fix the rational points. -/
theorem RationalPoint.smul_toComplex (g : ℂ ≃ₐ[K] ℂ) (P : RationalPoint A) :
    g • P.toComplex = P.toComplex :=
  A.mem_range_mapPoints_iff.1 ⟨P, rfl⟩ g

namespace Embedding

variable (c : Embedding A m)

/-- The embedding as a morphism to projective space with finite fibres (in fact of one point). -/
abbrev toMorphism : A.FiniteMorphismToProj where
  ι := Fin m
  coord := c.coord
  regular P :=
    have ⟨j, hP⟩ := exists_pointMem_of_iSup_eq_top c.cover P
    ⟨c.U j, c.s j, hP, Function.ne_iff.2 ⟨j, by simp [c.self, hP.pointValue_one]⟩,
      fun hQ _ => c.proportional_coord hQ⟩
  finite_fibre P := (Set.finite_singleton P).subset fun _ same =>
    (c.eq_of_proportional_coord same).symm

/-! ### The theta functions of the embedding -/

variable {x : A.PeriodIndex → ℝ} {P : RationalPoint A}

local notation "ϑ" => FiniteMorphismToProj.theta (toMorphism c)

/-! ### Values at rational points -/

/-- At a logarithm `x` of a rational point `P`, the vector of the theta functions is proportional to
the affine coordinates of `P` in each chart that contains `P`. -/
theorem proportional_theta (lift : expRealCoord x = P.toComplex) {j}
    (mem : PointMem P (c.U j)) :
    Proportional (algebraMap K ℂ ∘ c.affineCoord P j) (ϑ x) := by
  have chart := c.proportional_coord (P := P.toComplex) (mem.pointsMap _ _)
  simp only [Function.comp_def, ← pointValue_pointsMap mem _ (RingHom.comp_id _)]
  exact chart.symm.trans (lift ▸ c.toMorphism.lifts x)

/-- At a logarithm of a rational point, the ratios of the theta functions are algebraic numbers. -/
theorem hasRatiosIn_theta (lift : expRealCoord x = P.toComplex) :
    HasRatiosIn (algebraicClosure ℚ ℂ) (ϑ x) := by
  obtain ⟨l, mem⟩ := exists_pointMem_of_iSup_eq_top c.cover P
  have algebraic (a : K) : algebraMap K ℂ a ∈ algebraicClosure ℚ ℂ :=
    mem_algebraicClosure_iff.2 (Algebra.IsAlgebraic.isAlgebraic a).algebraMap
  exact .of_proportional (f := id) (fun _ _ => div_mem (algebraic _) (algebraic _))
    (c.proportional_theta lift mem).symm

/-- The height of a rational point under the embedding is the absolute logarithmic height of the
vector of the theta functions at any logarithm `x` of the point. -/
theorem height_eq [NumberField K] (lift : expRealCoord x = P.toComplex) :
    c.height P = absLogHeight (ϑ x) := by
  -- Each chart of the point gives this height. In the other charts the coordinates are zero by
  -- convention.
  let h (j) := absLogHeight (c.affineCoord P j)
  have chart {j} (mem : PointMem P (c.U j)) :
      absLogHeight (ϑ x) = h j :=
    (c.proportional_theta lift mem).symm.absLogHeight_eq_of_comp
  have le (j) : h j ≤ absLogHeight (ϑ x) := by
    by_cases mem : PointMem P (c.U j)
    · exact (chart mem).ge
    · have zero : c.affineCoord P j = 0 := funext fun _ => dite_eq_right mem
      simp [h, zero, absLogHeight_nonneg]
  obtain ⟨j, mem⟩ := exists_pointMem_of_iSup_eq_top c.cover P
  calc c.height P = ⨆ l, h l := by
        simp only [h, absLogHeight_eq_logHeight_div_finrank]
        exact Real.iSup_mul_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
    _ = absLogHeight (ϑ x) := IsGreatest.csSup_eq ⟨⟨j, (chart mem).symm⟩, Set.forall_mem_range.2 le⟩

/-! ### Generating sets -/

open MvPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {χ}
  (hom : IsComplexTorusHom A.periodMap.complexStructure τ.complexStructure χ)
include c hom

/-- A homomorphism from `A(ℂ)` to a principally polarised torus is zero if it kills a Zariski dense
set `T` of rational points. -/
theorem eq_zero_of_dense {T : Set (RationalPoint A)}
    (dense : ∀ O : A.toOver.left.Opens, Nonempty O → ∃ P ∈ T, PointMem P O)
    (kills : ∀ P ∈ T, ∀ x, expRealCoord x = P.toComplex → x ∈ χ.torusKer) : χ = 0 := by
  -- Embed the target by theta functions `θ`. The graph of `χ`, with the cone `Γ`, holds
  -- `ker χ × 0`. So its Zariski closure holds `A × 0`: read an equation `F` at `(Q, 0)` in the
  -- chart that gives the coordinates of `Q`.
  let f := c.toMorphism
  let θ := τ.thetaBasis 4
  have ample := τ.isAmpleFamily_thetaBasis_four
  -- By Lefschetz's theorem, `χ y` has the same image as `0` exactly when `y ∈ ker χ`.
  have origin {y} : Proportional (θ 0) (θ (χ.map (↑) *ᵥ y)) ↔ y ∈ χ.torusKer := by
    simp [θ, proportional_thetaBasis_iff]
  let graph (x) := segreProduct (ϑ x) (θ (χ.map (↑) *ᵥ x))
  let Γ := coneOver graph .univ
  have closure (Q : A.points (algebraMap K ℂ)) :
      segreProduct (c.coord Q) (θ 0) ∈ zeroLocus ℂ (vanishingIdeal ℂ Γ) := by
    intro F zero
    let F' : MvPolynomial _ ℂ := aeval (fun i => X i.1 * C (θ 0 i.2)) F
    have value (v) : eval v F' = aeval (segreProduct v (θ 0)) F := by
      simp only [F', eval_aeval_eq_aeval_eval, map_mul, eval_X, eval_C, segreProduct.eq_unfold]
    rw [← value]
    refine eval_pointValue_eq_zero_of_dense dense (fun P hP mem => ?_)
      (exists_pointMem_of_iSup_eq_top c.cover Q).choose_spec
    obtain ⟨x, lift⟩ := expRealCoord_surjective (RationalPoint.toComplex (A := A) P)
    have same := (c.proportional_theta lift mem).segreProduct (origin.2 (kills P hP x lift))
    exact (value _).trans (zero _ ⟨x, trivial, same.symm⟩)
  -- By Chow's theorem the graph is algebraic, so each `(x, 0)` is a point `(y, χ y)` of it. Hence
  -- `χ` maps all of `ℝ^{2g}` to integer vectors.
  have all (x) : x ∈ χ.torusKer := by
    have ne : c.coord (expRealCoord x) ≠ 0 := (f.lifts x).symm.ne_zero (f.ample.ne_zero x)
    obtain ⟨y, -, both⟩ := (f.ample.segreProduct_comp ample hom).mem_coneOver
      (segreProduct_ne_zero.2 ⟨ne, ample.ne_zero 0⟩) (closure (expRealCoord x))
    obtain ⟨first : Proportional (c.coord (expRealCoord x)) (ϑ y),
        second : Proportional (θ 0) (θ (χ.map (↑) *ᵥ y))⟩ :=
      (proportional_segreProduct_iff ne (ample.ne_zero 0)).1 both.symm
    have same : expRealCoord x = expRealCoord y :=
      c.eq_of_proportional_coord (first.trans (f.lifts y).symm)
    exact expRealCoord_mem_map_iff.1 ⟨y, origin.1 second, same.symm⟩
  simpa [← ext_iff] using eq_zero_of_forall_mulVec_mem_intVectors all

/-- Let the set `S` of rational points generate `A` (`Generates`): for some `n ≠ 0`, the rational
points `Q` with `n • Q` in the `End A`-module spanned by `S` are Zariski dense. A homomorphism `χ`
from `A(ℂ)` to a principally polarised torus is zero if it kills all rational points that are images
of points of `S` under endomorphisms `φ` of `A(ℂ)`. -/
theorem eq_zero_of_generates {S : Set (RationalPoint A)} (generates : Generates S)
    (kills : ∀ φ, IsComplexTorusHom A.periodMap.complexStructure
        A.periodMap.complexStructure φ →
      ∀ P ∈ S, ∀ x (Q : RationalPoint A), expRealCoord x = P.toComplex →
        expRealCoord (φ.map (↑) *ᵥ x) = Q.toComplex → φ.map (↑) *ᵥ x ∈ χ.torusKer) :
    χ = 0 := by
  -- The kernel of `χ` contains the module of `S`, since endomorphisms of `A` are endomorphisms of
  -- the torus.
  have module_le : endSpan S ≤ (χ.torusKer.map expRealCoord).comap RationalPoint.toComplex := by
    rw [endSpan, AddSubgroup.closure_le]
    rintro Q ⟨P, hP, f, isHom, eq⟩
    obtain ⟨φ, hφ, exp_eq⟩ := A.exists_isComplexTorusHom_of_isMonHom f
    obtain ⟨x, lift⟩ := expRealCoord_surjective P.toComplex
    have image : expRealCoord (φ.map (↑) *ᵥ x) = Q.toComplex :=
      (exp_eq x).trans (by rw [lift, eq]; rfl)
    exact ⟨_, kills φ hφ P hP x Q lift image, image⟩
  -- So a multiple `n χ` vanishes on a dense set.
  obtain ⟨n, n_ne, dense⟩ := generates
  refine (smul_eq_zero_iff_right n_ne).1 (c.eq_zero_of_dense (mod_cast hom.smul n)
    (T := {Q | n • Q ∈ endSpan S}) dense fun Q mem x lift => ?_)
  rw [mem_torusKer_nsmul, ← expRealCoord_mem_map_iff, map_nsmul, lift, ← map_nsmul]
  exact module_le mem

end Embedding

end AbelianVariety

end


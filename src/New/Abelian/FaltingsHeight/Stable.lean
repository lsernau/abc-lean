import Lib.Growth.Ackermann
import New.Abelian.FaltingsHeight.ZarhinHeight

/-!
# The Faltings height and the stable height are well defined

Let `A` be an abelian variety over a number field `K`, and `a : K → L` a finite extension. The
smooth multipliers over `L` of a regular top form `m` are a nonzero fractional ideal
(`exists_faltingsHeightLE`); this comes from the comparison with theta nulls in `ZarhinHeight`, in
place of the existence of Néron models. By the product formula its degree does not depend on `m`,
so it is the Faltings height over `L` (`exists_faltingsHeightOver_eq`). These heights do not
increase with `L`. They are bounded below, since one fixed integer multiple of the form is regular
over the integers of every `L`; so the stable height is their greatest lower bound
(`isGLB_stableFaltingsHeight`). The words are in the glossary of `Main`.

Reference: Milne, *Abelian Varieties* (notes v2.0), 2008, IV §6; Pazuki, *Heights, ranks and
regulators of abelian varieties*, 2016, Lemma 3.5.
-/

open Module NumberField FunctionField
open scoped nonZeroDivisors

namespace AbelianVariety

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] {A : AbelianVariety K} {m : TopFormModel K A.functionField A.dim} {a : K →+* L}
  {H : ℝ}

variable (a) in
/-- **The Faltings height is finite.** Over every number field `L ⊇ K` the smooth multipliers of a
regular top form are a nonzero fractional ideal. -/
theorem exists_faltingsHeightLE (hm : m.Regular) : ∃ H, FaltingsHeightLE m a H := by
  -- The height of the theta nulls and the discriminant of a torsion field bound the height over
  -- `K`, and the height does not increase under extension.
  let : Algebra K ℂ := (Classical.arbitrary (K →+* ℂ)).toAlgebra
  obtain ⟨σ, hσ, -⟩ := GrowthScale.exists_absorbs_le_ack 5 7
  obtain ⟨f⟩ := A.exists_finiteMorphismToProj
  have model := f.hasDefinitionFieldOfSmallDegree (s := A.dim + finrank ℚ K) (n := 0) hσ.dimAbsorbs
    (σ.le_dim_of_le_add_two (by omega)) (le_add_self.trans σ.strictMono.le_apply)
  have ground := f.faltingsHeightLE_absLogHeight_thetaNull model zero_le rfl (K' := K)
    (k := A.torsionField (2 * A.zarhinLevel 0 ^ 2)) (by simp) hm
  exact ⟨_, ground.baseChange hm a⟩

variable (a) in
/-- The Faltings height over `L` is the degree of the smooth multipliers of any regular top form. -/
theorem exists_faltingsHeightOver_eq (hm : m.Regular) : ∃ I : FractionalIdeal (𝓞 L)⁰ L, I ≠ 0 ∧
    (I : Set L) = multiplierModule m a ∧ A.faltingsHeightOver a = m.arakelovDegree I := by
  obtain ⟨-, I, hI, coe_eq, -⟩ := exists_faltingsHeightLE a hm
  refine ⟨I, hI, coe_eq, IsLeast.csInf_eq ⟨?_, ?_⟩⟩
  · obtain ⟨E, _, _, _, hE⟩ := A.exists_isFunctionFieldOver a
    exact ⟨m, E, _, _, _, I, hm, hE, hI, coe_eq.trans (coe_multiplierModule hE), rfl⟩
  · -- The degree for another form `m'` bounds the height computed with `m`.
    rintro _ ⟨m', E, _, _, _, J, hm', hE, hJ, J_eq, rfl⟩
    have bound : FaltingsHeightLE m' a (m'.arakelovDegree J) :=
      ⟨J, hJ, J_eq.trans (coe_multiplierModule hE).symm, le_rfl⟩
    obtain ⟨I', -, same, le⟩ := bound.of_regular hm' hm
    rwa [SetLike.coe_injective (same.trans coe_eq.symm)] at le

/-- For a regular top form, `FaltingsHeightLE m a H` says that the height over `L` is at most
`H`. -/
theorem faltingsHeightLE_iff (hm : m.Regular) :
    FaltingsHeightLE m a H ↔ A.faltingsHeightOver a ≤ H := by
  obtain ⟨I, hI, coe_eq, height_eq⟩ := exists_faltingsHeightOver_eq a hm
  refine ⟨fun ⟨J, _, same, le⟩ ↦ ?_, fun le ↦ ⟨I, hI, coe_eq, height_eq ▸ le⟩⟩
  rwa [SetLike.coe_injective (same.trans coe_eq.symm), ← height_eq] at le

/-- If the positive integer `n` is a smooth multiplier over `L`, then the height over `L` is at
least `archHeight m - log n`. -/
theorem archHeight_sub_log_le (hm : m.Regular) {n : ℕ} (hn : n ≠ 0)
    (mem : (n : L) ∈ multiplierModule m a) :
    archHeight m - Real.log n ≤ A.faltingsHeightOver a := by
  -- The ideal `I` of the multipliers contains `n`, so its orders are at most those of `n`.
  obtain ⟨I, hI, coe_eq, le⟩ := degreeBelow_iff.1 ((faltingsHeightLE_iff (a := a) hm).2 le_rfl)
  have count_le : primeAverage (I.count L ·) ≤ primeAverage fun v ↦ v.ord (n : L) :=
    primeAverage_mono fun v ↦ mod_cast v.count_le_ord (coe_eq.ge mem) (mod_cast hn)
  linarith [primeAverage_ord_natCast (K := L) n]

variable (A) in
/-- The stable height is the greatest lower bound of the heights over number fields. -/
theorem isGLB_stableFaltingsHeight :
    IsGLB {h | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (a : K →+* L),
      h = A.faltingsHeightOver a} A.stableFaltingsHeight := by
  obtain ⟨m, hm, -⟩ := A.exists_regular_and_forall_regular_iff
  obtain ⟨n, hn, mem⟩ := exists_natCast_mem hm
  refine isGLB_csInf ⟨_, K, _, ‹_›, .id K, rfl⟩ ⟨archHeight m - Real.log n, ?_⟩
  rintro _ ⟨L, _, _, a, rfl⟩
  exact archHeight_sub_log_le hm hn (mem a)

end AbelianVariety

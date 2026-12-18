import New.ModP.Saturation.HNFamily
import New.Zeta.HeightUpperBound.QuadrantDiscs
import New.Zeta.HeightUpperBound.Parameters

/-!
# Harder–Narasimhan fibres of families

This file gives the formal properties of the fibre that a step of the tree takes (`Step`), in
the upper bound for heights of the Castelnuovo–Severi inequality; plan and words of the folder are
in `Tree.Defs`. Let `X` be the filtration cone of a number field `L ∋ √-1`, with sum `∔`. A *family*
(`CenteredFamily`) is a rule `D ↦ y D` from uniform variables to centered points of `X` that
commutes with the local permutations; the family `1` is the information point `D ↦ 𝓘(D)`, of
squared norm the entropy, and `⟪y, 1⟫` is the *mass* of `y`.
Families `y v` at `0, 1, -1, ∞` are parabolic weights on a trivial bundle on `ℙ¹`, and the value at
`√-1` of its Harder–Narasimhan filtration is again a family. It is not homogeneous, so `fibre` takes
it in the unit `ϖ` of `Parameters` (`hnFibreInUnit`). It behaves much like the sum of the `y v`:
masses add (`inner_fibre_one`), it is additive over independent variables (`fibre_prod`), and it
keeps the order `LeAlong` of `ModP.Family.Order` (`leAlong_fibre`).
-/

open Set Discrete CatZeroCone ModP ParabolicBundle FiltrationCone
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound.HeightBoundParameters

variable {L : Type} [Field L] [NumberField L] (S : HeightBoundParameters L)

/-- The square root `I` of `-1` is none of the marked points `0, 1, -1, ∞`. -/
theorem I_notMem : ↑(S.I : L) ∉ range (fourMarkedPoints L) :=
  coe_notMem_range_fourMarkedPoints (mod_cast S.I_sq)

variable {X : FiltrationCone L} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [Nonempty Δ]
  {D : SampleSpace → Δ} {y : Option (Fin 3) → CenteredFamily X Δ}

instance : NeZero S.ϖ := ⟨S.ϖ_pos.ne'⟩

variable (y) in
/-- Regard the four families `y v` as parabolic weights of a bundle on `ℙ¹` at `0, 1, -1, ∞`. This
is the fibre at `I = √-1` of its Harder–Narasimhan filtration in the unit `ϖ`: multiply the weights
by `ϖ`, take the fibre, and divide by `ϖ` (`hnFibreInUnit`). -/
def fibre : CenteredFamily X Δ := hnFibreInUnit S.ϖ (fourMarkedPoints L) y (S.I : L)

/-- At a uniform variable `D` the fibre of families is the fibre of their values. -/
theorem fibre_apply (hD : Uniform D) :
    S.fibre y D = hnFibreInUnit S.ϖ (fourMarkedPoints L) (y · D) (S.I : L) := by
  have pure (E) := isCentered_fibre_hnFiltration S.I_notMem (z := fun v => (S.ϖ • y v) E)
  -- These fibres are centered, and fibres commute with local permutations.
  simp [fibre, CenteredFamily.fibre_hnFiltration_apply_of_isCentered (X := X) _
    (fun g _ => isSymmetryAction_ofConst.fibre (.ofLocalPerm g) ..) hD]

/-- The fibre of independent sums `(E, D) ↦ x v E ∔ y v D` is the independent sum of the fibres. -/
theorem fibre_prod [Nonempty Γ] {x : Option (Fin 3) → CenteredFamily X Γ} :
    S.fibre (fun v => (x v).prod (y v)) = (S.fibre x).prod (S.fibre y) := by
  obtain ⟨E, D, hP⟩ := exists_uniform_pair Γ Δ
  refine CenteredFamily.eq_of_apply_eq (pair E D) ?_
  -- Unfold the unit `ϖ`; the scaled values still depend on `E` alone and on `D` alone.
  simp only [S.fibre_apply, hP, hP.fst, hP.snd, CenteredFamily.prod_pair hP, hnFibreInUnit,
    smul_coneAdd S.ϖ]
  rw [FiltrationCone.fibre_hnFiltration_coneAdd S.I_notMem hP.independent
    (fun _ => (CenteredFamily.dependsOnVar _ hP.fst).nnreal_smul _)
    fun _ => (CenteredFamily.dependsOnVar _ hP.snd).nnreal_smul _, smul_coneAdd]

/-- **The fibre keeps the order.** If `x v` lies below `y v` along `f` up to `δ v`, that is,
`x v (E + f D) ∔ y v D` is within `δ v` of `x v E ∔ y v D` for independent uniform `E, D`, then the
same is true of the fibres within `∑ δ v`. -/
theorem leAlong_fibre [AddCommGroup Γ] {x : Option (Fin 3) → CenteredFamily X Γ} {f : Δ → Γ}
    {δ : Option (Fin 3) → ℝ}
    (h : ∀ v, LeAlong f (x v) (y v) (δ v)) : LeAlong f (S.fibre x) (S.fibre y) (∑ v, δ v) := by
  -- The fibre is additive over independent variables and `1`-Lipschitz in each datum.
  intro E D hE
  rw [← CenteredFamily.prod_pair hE, ← CenteredFamily.prod_pair (hE.shear f), ← S.fibre_prod]
  grw [S.fibre_apply hE, S.fibre_apply (hE.shear f), dist_hnFibreInUnit_le, ← h _ hE]
  simp only [CenteredFamily.prod_pair, hE, hE.shear f, le_refl]

/-- The mass `⟪·, 1⟫` of the fibre is the sum of the masses of the data. -/
theorem inner_fibre_one : ⟪S.fibre y, 1⟫ = ∑ v, ⟪y v, 1⟫ :=
  inner_one_eq_sum fun _ hD _ => S.fibre_apply hD ▸ sum_inner_le_inner_hnFibreInUnit

/-- Adding `a v` times the family `1` to the data adds `∑ a v` times `1` to the fibre, as the masses
add. -/
theorem fibre_coneAdd_smul_one (a : Option (Fin 3) → ℝ≥0) :
    S.fibre (fun v => y v ∔ a v • 1) = S.fibre y ∔ (∑ v, a v) • 1 :=
  hnFibreInUnit_coneAdd_smul S.inner_fibre_one.le a

end HeightUpperBound.HeightBoundParameters


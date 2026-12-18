import Lib.Hermitian.Datum.ExtensionAut
import Lib.Hermitian.Model.GaloisLie
import New.Period.AlgebraicPoint.Continuity
import Lib.Automorphic.Holomorphic.VanishingIdeal
import New.Period.JetConditions.HeckeValues
import Lib.LinearAlgebra.Subspace.Tensor

/-!
# The setting of the determinant method

The step Large orbits compares the Hecke orbits of two points `x` and `y` of a Shimura variety whose
reductions modulo a prime `p` are isogenous, where `x` is fixed by a rational torus; on a modular
curve `x` is a CM point. It measures a set of points by the number of linear conditions that
vanishing to order `j` there imposes on products of two forms (`jetConditions`, defined in
`UpperBound`). Points on few small subvarieties impose few conditions (`UpperBound`), while the
whole domain imposes many (`LowerBound`). Fix Hecke maps `β`, and call *neighbours* of `x` its Hecke
images that agree with the isogeny away from `p` and have a bounded denominator, and their Galois
conjugates. The points `β y` impose in order `j` at most twice as many conditions as the points
`β z` in order `j Q ^ 10`, for a small `Q` and some neighbour `z`. Otherwise a nonzero minor would
be too small `p`-adically for Liouville's inequality. The main theorem of the method,
`CongruenceTower.ForcesZeroAt.exists_sum_finrank_le` in `Translates.Determinant.Main`, is the
abstract form of this. Read `HeckeValues`, this file, `UpperBound` and `LowerBound` in this order.

Here `𝔤` is a Lie algebra over `ℤ` with hermitian symmetric domain `𝒳`, and `T` is a *congruence
tower*, a projective model of an arithmetic quotient of `𝒳` with the Galois action on its congruence
covers. For a totally real field `F`, the domain `𝒳_F` of the Weil restriction of `𝔤 ⊗ F` to `ℚ`
contains `𝒳` diagonally, as for Hilbert modular varieties. In the statements it is given by a term
`E` or `X` of type `WeilRestriction`. One chooses `F` so that matrices made from the torus of `x`
become rational. Points, their fields and heights are taken on `𝒳`; Hecke maps (rational
automorphisms) act on `𝒳_F`.

## Glossary

* `IsDominatedForm`: a form with bounds at all places in terms of the projective coordinates.
* `HasDominatedJets`: spaces of conditions in the span of values of vectors of dominated forms.
-/

open Matrix Polynomial

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n}

/-- Let `θ` be the projective coordinates, of weight `k`, of the model of least level in the
congruence tower `T`. The function `f` is a form of some level and of weight `k d`, integral over
`ℤ[θ]` and at most `2 ^ e ‖θ‖ ^ d`. It imitates a homogeneous integer polynomial of degree `d` in
`θ` with coefficients of size `2 ^ e`. The entries of the interpolation determinant are such forms,
and Liouville's inequality bounds their nonzero values at algebraic points from below. -/
structure CongruenceTower.IsDominatedForm (T : D.CongruenceTower) (e d : ℕ) (f : D.holomorphic) :
    Prop where
  /-- It is a form of degree `d` and of some level: a congruence subgroup fixes `f X ^ d`. -/
  hasLevel : monomial d f ∈ D.smoothPolys T.weight
  /-- It is bounded by `‖θ‖ ^ d` at all places, up to `2 ^ e` at the infinite ones. -/
  dominates : Size.IntegrallyDominates e d (D.holomorphicComponent T.θ) f

namespace CongruenceTower.IsDominatedForm

variable {T : D.CongruenceTower} {ι : Type} [Fintype ι]

/-- Degrees and logarithmic sizes add in products. -/
theorem prod {e d : ι → ℕ} {f : ι → _} (hf : ∀ i, T.IsDominatedForm (e i) (d i) (f i)) :
    T.IsDominatedForm (∑ i, e i) (∑ i, d i) (∏ i, f i) where
  hasLevel := by
    simpa [← C_mul_X_pow_eq_monomial, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] using
      prod_mem fun i (_ : i ∈ Finset.univ) ↦ (hf i).hasLevel
  dominates := .prod fun i _ ↦ (hf i).dominates

/-- A determinant of size `ρ ≤ 2 ^ e` is a sum of at most `2 ^ (ρ e)` products of `ρ` entries. -/
theorem det {e d ρ : ℕ} {M : Matrix (Fin ρ) (Fin ρ) _} (hM : ∀ i j, T.IsDominatedForm e d (M i j))
    (le : ρ ≤ 2 ^ e) : T.IsDominatedForm (ρ * (e + e)) (ρ * d) M.det where
  hasLevel := by
    -- Each term has the degree `ρ d`.
    have det_eq : monomial (ρ * d) M.det = (M.map (monomial d)).det := by
      simp [det_apply, ← C_mul_X_pow_eq_monomial, Finset.prod_mul_distrib, pow_mul']
    exact det_eq ▸ det_mem_of_forall_mem fun i j ↦ (hM i j).hasLevel
  dominates := by
    simpa using Size.IntegrallyDominates.det (fun i j ↦ (hM i j).dominates) (by simpa)

end CongruenceTower.IsDominatedForm

/-- Let `V x j` be spaces of vectors, for points `x` of the domain and orders `j`; in use they are
the linear conditions for vanishing to order `j` at images of `x` in a larger domain. The space
`V y j` lies in the span of the values at `y` of vectors `g` of forms of degree and logarithmic
height `e` (`IsDominatedForm`) whose jets of order below `m` at any `x` lie in `V x i` for
`i ≥ m + e`. These `g` are the columns of the matrix in `Translates.Determinant.Main`, one for
each derivative, so the rows in the picture of `HeckeValues`. The model is a family of
functions `Ψ` on `𝒳 × 𝒳`, with its jets `V x j` at `(x, x)`: apply a partial derivative of order
below `j` to `Ψ` and restrict to the diagonal. This loses the order `j`; in use `e` is `j` times a
small factor. -/
def CongruenceTower.HasDominatedJets (T : D.CongruenceTower) {ι : Type}
    (V : D.domain → ℕ → Submodule ℂ (ι → ℂ)) (y : D.domain) (j e : ℕ) : Prop :=
  V y j ≤ .span ℂ {(evalAtPoint y <| g ·) | (g : ι → D.holomorphic)
    (_ : ∀ i, T.IsDominatedForm e e (g i))
    (_ : ∀ x m, ∀ i ≥ m + e, (D.vanishingIdeal x m).jets ℂ g ≤ V x i)}

namespace CongruenceTower.HasDominatedJets

open Submodule

variable {T : D.CongruenceTower} {y : D.domain} {ι : Type} {j e : ℕ}

/-- **Sums.** A sum of families with dominated jets (`HasDominatedJets`) has dominated jets. -/
theorem iSup {A : Sort*} {V' : A → _} (h : ∀ a, T.HasDominatedJets (V' a) y j e) :
    T.HasDominatedJets (ι := ι) (fun x i ↦ ⨆ a, V' a x i) y j e :=
  iSup_le fun a ↦ (h a).trans <| span_mono fun _ ⟨g, dominated, jets, eq⟩ ↦
    ⟨g, dominated, fun x m i le ↦ (jets x m i le).trans (le_iSup (V' · x i) a), eq⟩

/-- **Products.** Let the spaces `V t x j` have dominated jets for each `t : κ`. So have their
tensor products, with degree and height multiplied by `#κ`. -/
theorem tensor [Finite ι] {κ : Type} [Fintype κ] {V : κ → D.domain → ℕ → Submodule ℂ (ι → ℂ)}
    (h : ∀ t, T.HasDominatedJets (V t) y j e) :
    T.HasDominatedJets (fun x i ↦ tensor fun t ↦ V t x i) y j (Fintype.card κ * e) := by
  -- Multiply vectors `g t` that serve the factors.
  refine tensor_le h fun c mem ↦ ?_
  choose g dominated jets values using mem
  refine subset_span ⟨fun p ↦ ∏ t, g t (p t), fun p ↦ ?_, fun x m i le ↦ ?_, by simp [← values]⟩
  · simpa using IsDominatedForm.prod fun t ↦ dominated t (p t)
  · exact Ideal.jets_prod_le_tensor.trans <| tensor_mono fun t ↦
      jets t x m i (by nlinarith [Fintype.card_pos_iff.2 ⟨t⟩])

end CongruenceTower.HasDominatedJets

end HermitianDatum

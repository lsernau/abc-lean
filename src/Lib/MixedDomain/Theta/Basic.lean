import Lib.MixedDomain.Analytic.Chart
import Lib.Projective.Cone.Proportional
import Lib.Theta.Series
import Lib.Hermitian.Siegel.Holomorphic

/-!
# Theta functions on a mixed domain

This file defines the theta coordinates that map the fibres of a mixed Shimura variety over its pure
base to projective space. A point of the mixed domain of `M` is `p = (y, v, s)`, with `y` in a
hermitian symmetric domain, `v ∈ V_ℝ` and `s ∈ W_ℂ`. We write `E` for the polarisation of `V`, and
`ψ k` for the `k`-th coordinate of the bracket `V × V → W`.

The endomorphism `ε_k` of the abelian fibres pulls `E` back to `E - ψ k`. The theta functions of
level four at `v`, and those at `ε_k v` times `exp (-2 π i s k)`, then have the same factor of
automorphy. Together they form the vector `unitaryCoord`, and a common factor turns it into the
holomorphic vector `thetaCoord`. Each entry has a kind `o`: `none` (the base kind) for the functions
at `v`, and `some k` for those at `ε_k v`. That `thetaCoord` is holomorphic is proved in
`Lib.MixedDomain.Analytic.Holomorphic`, and that it embeds the fibres in
`Lib.MixedDomain.Theta.Coord`.

The modulus of the common factor enters `Point.fibreSize`, which measures how far out a point lies
in the fibres. Its growth is the condition on period maps
(`Lib.MixedDomain.Monodromy.NormalFunction`), and it defines the metric of Siegel's count
(`Lib.MixedDomain.Model.Section`).

Reference: Gao, *Towards the André–Oort conjecture for mixed Shimura varieties*, 2017, §2.3, Lemma
2.12 (after Pink 1990, 2.26); Mumford, *On the equations defining abelian varieties I*, 1966.
-/

open Matrix Complex
open scoped Real

noncomputable section

namespace PolarizedMixedDatum

variable {β : Type}

/-! ### The linear form on `W` attached to a kind -/

/-- The linear form `χ_o` on `W` attached to a kind `o`: it is `s ↦ -s k` for `some k`, and zero for
the base kind `none`. The theta coordinates of kind `o` depend on `s` through
`exp (2 π i χ_o s)`. -/
def character (R : Type) [CommRing R] (o : Option β) : (β → R) →ₗ[R] R := o.elim 0 (-.proj ·)

@[simp] theorem character_none {R : Type} [CommRing R] (s : β → R) : character R none s = 0 := rfl

@[simp] theorem character_some {R : Type} [CommRing R] (k : β) (s : β → R) :
    character R (some k) s = -s k := rfl

/-- The linear forms `χ_o` commute with a change of the coefficient ring. -/
theorem map_character {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (o : Option β)
    (s : β → R) : φ (character R o s) = character S o (φ ∘ s) := by
  cases o <;> simp

/-- A kind for `W ⊕ W'` determines a kind for each summand, at least one of them `none`, and its
linear form is the sum of their linear forms. -/
theorem character_sum {R β' : Type} [CommRing R] (o : Option (β ⊕ β')) (s : β ⊕ β' → R) :
    character R o s = character R (o.bind Sum.getLeft?) (s ∘ .inl) +
      character R (o.bind Sum.getRight?) (s ∘ .inr) := by
  obtain _ | k | k := o <;> simp

/-- The theta functions of kind `o` carry the factor `exp (2 π i χ)` of the character `χ = 0` or
`χ = -s k`, and `-Im χ ≤ ‖Im s‖`. -/
theorem neg_im_character_le [Fintype β] (o) (s : β → ℂ) : -(character ℂ o s).im ≤ ‖im ∘ s‖ := by
  obtain _ | i := o
  · simp
  · simpa using (le_abs_self _).trans (norm_le_pi_norm (im ∘ s) i)

/-! ### The tori and their endomorphisms -/

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (M : PolarizedMixedDatum n α β)

/-- The action of `𝔢` on `V` is a polarised representation of weight one. -/
theorem isPolarizedRep : M.pure.IsPolarizedRep (M.rep ℝ) ((2 : ℝ) • -J α ℝ) :=
  ⟨M.rep_lie_eq_commutator, by simp [transpose_rep_mul_J], fun _ => rep_mul_self_of_mem_domain,
    fun _ => posDef_fibreHodgeForm⟩

/-- The entries of the period matrix are holomorphic functions on the pure domain. -/
theorem isHolomorphic_τ (a b : α) : M.pure.IsHolomorphic fun y => (M.τ y).val a b :=
  M.isPolarizedRep.isHolomorphic_entry (fun _ => M.complexStructure_eq) a b

/-- The polarisation `E` pulls back along `ε_o` to `E + χ ∘ ψ`, for the linear form
`χ = character R o` and the bracket `ψ = pairing`. -/
theorem bilinForm_neg_J_ε {R : Type} [CommRing R] (o : Option β) (v v' : α ⊕ α → R) :
    bilinForm (-J _ ℤ) ((M.ε o).map (↑) *ᵥ v) ((M.ε o).map (↑) *ᵥ v') =
      bilinForm (-J _ ℤ) v v' + character R o (M.pairing R v v') := by
  cases o <;> simp [ε_none, pairing_eq_sub]

/-! ### The coordinates -/

/-- The real coordinates `x_o = ε_o v` of the image of `p = (y, v, s)` on the principally polarised
torus of `τ y`, a linear function of `p`. The theta functions of kind `o` are evaluated at this
point. -/
def torusPoint (o : Option β) : M.Point →L[ℝ] α ⊕ α → ℝ :=
  ((M.ε o).map (↑)).mulVecLin.toContinuousLinearMap ∘L Point.v

theorem torusPoint_apply (o p) : M.torusPoint o p = (M.ε o).map (↑) *ᵥ p.v := rfl

/-- As `ε_o` commutes with `𝔢`, the point `(y, ε_o v, s)` has the holomorphic coordinate `ε_o ζ`. -/
theorem abelianFibreCoord_torusPoint (o p b) :
    (Point.mk p.y (M.torusPoint o p) p.s : M.Point).abelianFibreCoord b =
      (M.ε o).map (↑) *ᵥ p.abelianFibreCoord b := by
  have commute : Commute (M.abelianFibreProj b p.y) ((M.ε o).map (↑)) :=
    ((Commute.one_left _).smul_left _).sub_left (M.commute_rep _ (M.commute_ε · o))
  simp [Point.abelianFibreCoord, torusPoint_apply, ofReal_comp_intCast_mulVec, ← commute.eq]

/-- The logarithm `L = -π i E (v, ζ)` of the factor that makes the unitary theta coordinates
holomorphic. Here `ζ = p.abelianFibreCoord` is the holomorphic coordinate of `p = (y, v, s)` along
the abelian fibre, in the chart at the base point. The moduli of the unitary coordinates are
periodic in `v`, so `ϱ = Re L` measures the growth of the holomorphic ones along that fibre. -/
def logFactor (p : M.Point) : ℂ :=
  -π * I * bilinForm (-J _ ℤ) (ofReal ∘ p.v) (p.abelianFibreCoord M.pure.base)

/-- Passing from `(y, v, s)` to `(y, ε_o v, s)` lowers `L` by
`π i χ_o (ψ (v, ζ)) = 2 π i χ_o (σ - s)`, where `σ` is the holomorphic coordinate along the
torus. -/
theorem logFactor_torusPoint (o p) : M.logFactor (.mk p.y (M.torusPoint o p) p.s) =
    M.logFactor p - 2 * π * I * character ℂ o (p.centralCoord M.pure.base - p.s) := by
  -- The left side is `-π i E (ε_o v, ε_o ζ)`, and `σ - s = ψ (v, ζ) / 2`.
  rw [logFactor, abelianFibreCoord_torusPoint, Point.v_mk, torusPoint_apply, ofReal_comp_mulVec]
  refine (congrArg _ (M.bilinForm_neg_J_ε ..)).trans ?_
  simp [logFactor, Point.centralCoord]
  ring

/-- The unitary theta coordinates of `p = (y, v, s)`. The entry `(o, c)` is `exp (2 π i χ_o s)`
times the theta function with characteristic `c / 4` at `x_o = ε_o v`, in the unitary normalisation
(in which periods change it only by factors of modulus one). -/
def unitaryCoord (p : M.Point) (c : Option β × ThetaChar α 4) : ℂ :=
  exp (2 * π * I * character ℂ c.1 p.s) * (M.τ p.y).unitaryThetaVector 4 (M.torusPoint c.1 p) c.2

/-- The theta coordinates of `p`: the vector `unitaryCoord p` times the common factor
`exp (logFactor p)`. They are holomorphic on the mixed domain, and serve as homogeneous coordinates
on the fibres of its arithmetic quotient. -/
def thetaCoord (p : M.Point) : Option β × ThetaChar α 4 → ℂ :=
  exp (M.logFactor p) • M.unitaryCoord p

theorem proportional_unitaryCoord (p : M.Point) :
    Proportional (M.unitaryCoord p) (M.thetaCoord p) :=
  ⟨_, exp_ne_zero _, rfl⟩

/-- Let `p` be a point of the domain, `ζ` its holomorphic coordinate along the abelian fibre in the
chart at the base point `b` (`abelianFibreCoord`), and `t = Re ζ`. Then the value at `t` of the
Hodge form at `b`, which is positive definite, is at most `ϱ = Re (logFactor p)`, the logarithm of
the modulus of the factor that makes the theta coordinates holomorphic. -/
theorem fibreHodgeForm_le_re_logFactor {p : M.Point} (hp : p ∈ M.domain) {t}
    (ht : t = re ∘ p.abelianFibreCoord M.pure.base) :
    t ⬝ᵥ M.fibreHodgeForm M.pure.base *ᵥ t ≤ (M.logFactor p).re := by
  -- Write `H_y` and `H_b` for the Hodge forms at `y` and at the base point `b`. Add the value of
  -- `H_y` at `v - t`, multiply by `π ≥ 1`, and use `H_y (v - t) = H_b t` and `Im ζ = 2 ρ(b) t`.
  have base := M.pure.base_mem_domain
  have nonneg {y} (hy : y ∈ M.pure.domain) (w) : 0 ≤ w ⬝ᵥ M.fibreHodgeForm y *ᵥ w :=
    (posDef_fibreHodgeForm hy).posSemidef.dotProduct_mulVec_nonneg w
  calc _ ≤ π * ((p.v - t) ⬝ᵥ M.fibreHodgeForm p.y *ᵥ (p.v - t) +
          t ⬝ᵥ M.fibreHodgeForm M.pure.base *ᵥ t) := by
        nlinarith [nonneg hp (p.v - t), nonneg base t, Real.two_le_pi]
    _ = π * (p.v ⬝ᵥ M.fibreHodgeForm M.pure.base *ᵥ t) := by
        rw [ht, Point.fibreHodgeForm_mulVec_sub_re base hp, ← add_dotProduct, sub_add_cancel]
    _ = π * bilinForm (-J _ ℤ) p.v (im ∘ p.abelianFibreCoord M.pure.base) := by
        simp [fibreHodgeForm, ht, Point.im_abelianFibreCoord base hp,
          bilinForm_apply, map_intCast_J,
          neg_mulVec, smul_mulVec]
    _ = (M.logFactor p).re := by simp [logFactor, ↓bilinForm_neg_J, dotProduct]

theorem re_logFactor_nonneg {p : M.Point} (hp : p ∈ M.domain) : 0 ≤ (M.logFactor p).re :=
  ((posDef_fibreHodgeForm M.pure.base_mem_domain).posSemidef.dotProduct_mulVec_nonneg _).trans
    (M.fibreHodgeForm_le_re_logFactor hp rfl)

/-! ### The size along the fibres -/

variable {M}

/-- An automorphism keeps the imaginary part of the toric coordinate. -/
theorem Aut.im_s_smul (a : M.Aut) {x : M.Point} : im ∘ (a • x).s = im ∘ x.s := by
  ext
  simp

namespace Point

/-- The size `ϱ + ‖Im s‖ + 1` of the point `q = (y, v, s)` along the fibres, where
`ϱ = Re (logFactor q)`. It bounds `Im s`, controls the holomorphic coordinate along the abelian
fibre, and bounds the imaginary part of that along the torus from above. Majorants for it on
a holomorphic family of points are the growth condition under which the Phragmén–Lindelöf principle
is applied. -/
def fibreSize (q : M.Point) : ℝ := (M.logFactor q).re + ‖im ∘ q.s‖ + 1

theorem re_logFactor_le_fibreSize (q : M.Point) : (M.logFactor q).re ≤ q.fibreSize := by
  grw [fibreSize, ← norm_nonneg, ← zero_le_one, add_zero, add_zero]

variable {q : M.Point} (hq : q ∈ M.domain)
include hq

/-- The size `fibreSize` bounds `‖Im s‖`, since `ϱ ≥ 0`. -/
theorem norm_im_le_fibreSize : ‖im ∘ q.s‖ ≤ q.fibreSize := by
  grw [fibreSize, ← M.re_logFactor_nonneg hq, zero_add, ← zero_le_one, add_zero]

theorem one_le_fibreSize : 1 ≤ q.fibreSize :=
  le_add_of_nonneg_left (add_nonneg (M.re_logFactor_nonneg hq) (norm_nonneg _))

/-- The size `fibreSize` is an upper bound for the imaginary parts of the holomorphic coordinates
`centralCoord` along the torus. -/
theorem im_centralCoord_le (k) : (q.centralCoord M.pure.base k).im ≤ q.fibreSize := by
  -- Compare `ϱ` at `q` and at `q' = (y, ε_k v, s)`.
  let q' : M.Point := .mk q.y (M.torusPoint k q) q.s
  have shift : 2 * π * (q.centralCoord M.pure.base k).im =
      2 * π * (q.s k).im + (M.logFactor q).re - (M.logFactor q').re := by
    simp [q', logFactor_torusPoint]
    ring
  calc _ ≤ (M.logFactor q).re + (q.s k).im := by
        -- Drop the last term of `shift`, and use `ϱ ≤ 2 π ϱ`.
        nlinarith [M.re_logFactor_nonneg (p := q') hq, M.re_logFactor_nonneg hq, Real.two_le_pi]
    _ ≤ q.fibreSize := by
        grw [fibreSize, ← neg_im_character_le k, ← zero_le_one]
        simp

end Point

end PolarizedMixedDatum

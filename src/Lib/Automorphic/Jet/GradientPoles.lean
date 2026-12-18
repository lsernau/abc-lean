import Lib.Automorphic.Jet.Gradient

/-!
# Values and poles of the jets of coordinates

This file bounds the poles of the *jets* of meromorphic coordinates `t` on a hermitian symmetric
domain: low `t`-derivatives of the *gradients* `ξ_i`, the vectors of the Lie algebra `𝔤` that
correspond to the `dt_i` under the Killing form (see `Jet.Gradient`). Let `A` be a ring of
meromorphic functions that is stable under the derivatives of a chart and contains its
coordinates, and let `u ∈ A` clear the poles of the Jacobian matrix `J` of `t` and of `J⁻¹`. Then
the jets and their first derivatives lie in `A` after multiplication by `u ^ 7`
(`Chart.pow_mul_gradientJet_mem`). Indeed, `u ∂/∂t_k` preserves `A`, and the Leibniz rule does the
rest. Cramer's rule gives such a `u` from one that clears the poles of the `t_i` and of `1 / det J`
(`Chart.pow_mul_jacobian_mem`). So the jets of local coordinates at `y` are regular at `y`, and
their gradients lie in the `i`-eigenspace `𝔭⁺_y` of `ad y` (`col_gradient_mem_pPlus`). `Jet.Graded`
and `Lib.Hermitian.SymmetricSpace.HodgeFrame` use these facts; `SmallForms.JetProductPolynomials`
takes for `A` the holomorphic functions of polynomial growth.

Reference: Milne, Canonical models of (mixed) Shimura varieties and automorphic vector bundles,
1990, III Prop 3.2, Rem 3.6.
-/

open Matrix Set
open Derivation (jacobian)

noncomputable section

namespace HermitianDatum

open HermitianDatum.Meromorphic RiemannDomain.Meromorphic

variable {n : ℕ} {D : HermitianDatum n}

/-- Evaluation at `y` commutes with forming the Killing products of vectors regular at `y`. -/
theorem Meromorphic.map_value_killingProducts {y : D.domain} {α : Type}
    {U : Matrix (Fin n) α D.Meromorphic} (hU : ∀ i a, U i a ∈ D.riemannDomain.regularAt y)
    (o : Option α) :
    (D.killingProducts U o).map (·.value y) = D.killingProducts (U.map (·.value y)) o := by
  let U' : Matrix (Fin n) α (D.riemannDomain.regularAt y) := of fun i a ↦ ⟨U i a, hU i a⟩
  have lift : (D.killingProducts U' o).map Subtype.val = D.killingProducts U o :=
    D.map_killingProducts (D.riemannDomain.regularAt y).val.toRingHom o
  rw [← lift]
  exact D.map_killingProducts (evalAt y).toRingHom o

namespace Chart

variable {c : D.Chart} {t : Fin D.dim → D.Meromorphic} {y : D.domain}

/-- The values at `y` of the gradients of local coordinates at `y` lie in `𝔭⁺_y`. -/
theorem IsCoordAt.col_gradient_mem_pPlus (ht : c.IsCoordAt t y) (i) :
    ((c.gradient t).map (·.value y)).col i ∈ D.pPlus y := by
  -- They are a basis of `𝔭⁺_y` times the Jacobian matrix.
  rw [gradient, map_value_mul (c.plusBasis_mem c.coordFun_mem_regularAt)
    (by exact fun p i ↦ c.del_mem_regularAt p (ht.mem i)), map_value_plusBasis]
  exact (c.tangent_neg_grading_coord y.2).le (c.plusBasis_mulVec_mem_tangent ..)

section Poles

variable {A : Subalgebra ℂ D.Meromorphic} (coord_mem : ∀ p, c.coordFun p ∈ A)
  (del_mem : ∀ x ∈ A, ∀ p, c.del p x ∈ A) {u : D.Meromorphic} (u_mem : u ∈ A)
include del_mem u_mem

/-- **Poles of the Jacobian matrix.** Let the ring `A` be stable under the derivatives of the chart,
and let `J` be the Jacobian matrix of the `N` coordinates `t`. If `u`, the `u t_i` and `u / det J`
lie in `A`, then `u ^ (3 N) J` and `u ^ (3 N) J⁻¹` have entries in `A`. -/
theorem pow_mul_jacobian_mem (clears : ∀ i, u * t i ∈ A)
    (clears_det : u * (jacobian c.del t).det⁻¹ ∈ A) (i j) :
    u ^ (3 * D.dim) * jacobian c.del t i j ∈ A ∧
      u ^ (3 * D.dim) * (jacobian c.del t)⁻¹ i j ∈ A := by
  -- By the Leibniz rule `u³ J` has entries in `A`, and so has its adjugate.
  set J := jacobian c.del t
  have leibniz (i p) : (u ^ 3 • J) i p ∈ A := (c.del p).pow_mul_apply_mem (r := 1) u_mem
    (fun x hx ↦ mul_mem u_mem (del_mem x hx p)) (by simpa using clears i)
  -- Write `u ^ (3 N) = (u³) ^ (N - 1) u³`. Use `J⁻¹ = adj J / det J` and
  -- `adj (u³ J) = (u³) ^ (N - 1) adj J`.
  have cramer : (u ^ 3) ^ (D.dim - 1) * u ^ 3 * J⁻¹ i j =
      u ^ 2 * (u * J.det⁻¹) * (u ^ 3 • J).adjugate i j := by
    simp [inv_def, adjugate_smul]
    ring
  rw [pow_mul, ← pow_sub_one_mul i.pos.ne', cramer, mul_assoc]
  exact ⟨mul_mem (pow_mem (pow_mem u_mem 3) _) (leibniz i j),
    mul_mem (mul_mem (pow_mem u_mem 2) clears_det) (adjugate_apply_mem leibniz i j)⟩

variable (clears : ∀ i j, u * jacobian c.del t i j ∈ A ∧ u * (jacobian c.del t)⁻¹ i j ∈ A)
include coord_mem clears

/-- **Poles of jets.** Let the ring `A` be stable under the derivatives of the chart and contain its
coordinates. Let `J` be the Jacobian matrix of the coordinates `t`, and let `u ∈ A` be such that
`u J` and `u J⁻¹` have entries in `A`. Then the entries of the jets of `t` and their first
derivatives lie in `A` after multiplication by `u ^ 7`: a gradient has a simple pole, and each of at
most three derivatives raises the order by at most two. -/
theorem pow_mul_gradientJet_mem (j a) : u ^ 7 * c.gradientJet t j a ∈ A ∧
    ∀ k, u ^ 7 * c.partialDerivWrt t k (c.gradientJet t j a) ∈ A := by
  -- Measure poles by powers of `u`. Both the gradients and the operators `∂/∂t_k` have a simple
  -- pole, so a jet of order `r` has a pole of order at most `2 r + 1`.
  have gradients (i) : u ^ 1 * c.gradient t a i ∈ A := by
    simpa [gradient, Matrix.mul_apply, Finset.mul_sum, mul_left_comm u] using
      sum_mem fun p _ ↦ mul_mem (c.plusBasis_mem coord_mem a p) (clears i p).1
  -- The operator `u ∂/∂t_k` is a combination of the `∂_p` with coefficients in `A`.
  have keeps (k x) (hx : x ∈ A) : u * c.partialDerivWrt t k x ∈ A := by
    simpa [partialDerivWrt, Finset.mul_sum, mul_assoc] using
      sum_mem fun p _ ↦ mul_mem (clears p k).2 (del_mem x hx p)
  -- By the Leibniz rule a derivative raises the order of a pole by at most two.
  let poles (r : ℕ) : Submodule ℂ (Fin n → D.Meromorphic) :=
    A.toSubmodule.comap (.mulLeft ℂ (u ^ (2 * r + 1)) ∘ₗ .proj a)
  have step (k r x) (hx : x ∈ poles r) : c.partialDerivWrt t k ∘ x ∈ poles (r + 1) :=
    Derivation.pow_mul_apply_mem _ u_mem (keeps k) hx
  have jet : c.gradientJet t j ∈ poles j.order := j.jet_mem poles gradients step
  have weaken {r x} (hx : x ∈ poles r) (le : 2 * r + 1 ≤ 7) : u ^ 7 * x a ∈ A := by
    rw [← pow_sub_mul_pow u le, mul_assoc]
    exact mul_mem (pow_mem u_mem _) hx
  have order := j.order_le
  exact ⟨weaken jet (by omega), fun k ↦ weaken (step k _ _ jet) (by omega)⟩

/-- Let the ring `A` be stable under the derivatives of the chart and contain its coordinates. Let
`u ∈ A` be such that `u J` and `u J⁻¹` have entries in `A`, for the Jacobian matrix `J` of `t`. Then
a Killing product `B(v, v')`, `B(v, [v', v''])` or `B(∂_k v, v')` of jets (`jetProducts`) lies in
`A` after multiplication by `u ^ 21`: it has at most three factors, each cleared by `u ^ 7`. -/
theorem pow_mul_mem_of_mem_jetProducts {x} (hx : x ∈ c.jetProducts t) : u ^ 21 * x ∈ A := by
  -- If `u ^ 7 U` has entries in `A`, so have its Killing products, which are homogeneous in `U`.
  have poles := pow_mul_gradientJet_mem coord_mem del_mem u_mem clears
  have products {α} {U : Matrix (Fin n) α _} (hU : ∀ a j, u ^ 7 * U a j ∈ A) (o j j') :
      u ^ 21 * D.killingProducts U o j j' ∈ A := by
    have mem : D.killingProducts (u ^ 7 • U) o j j' ∈ A :=
      D.killingProducts_mem_subring (A := A.toSubring) hU o j j'
    cases o
    · -- The Gram matrix has degree two, so `mem` carries the factor `u ^ 14`.
      simpa [LieLattice.killingProducts, ← mul_assoc, ← pow_add] using mul_mem (pow_mem u_mem 7) mem
    · -- The products `B(v, [v', v''])` have degree three, so `mem` carries the factor `u ^ 21`.
      simpa [LieLattice.killingProducts, ← mul_assoc, ← pow_add] using mem
  obtain ⟨⟨o | k, j, j'⟩, rfl⟩ := hx
  · exact products (fun a j ↦ (poles j a).1) o j j'
  · -- The product `B(∂_k v, v')` is an entry of the Gram matrix of the pair `∂_k v`, `v'`.
    let pair := of fun a ↦ ![c.partialDerivWrt t k (c.gradientJet t j a), c.gradientJet t j' a]
    exact products (U := pair)
      (fun a ↦ Fin.forall_fin_two.2 ⟨(poles j a).2 k, (poles j' a).1⟩) none 0 1

end Poles

/-- The jets of local coordinates at `y` are regular at `y`. -/
theorem IsCoordAt.gradientJet_mem_regularAt (ht : c.IsCoordAt t y) (j : JetIndex (Fin D.dim))
    (a : Fin n) : c.gradientJet t j a ∈ D.riemannDomain.regularAt y := by
  -- The Jacobian determinant is a unit at `y`, so the bounds for the poles hold with `u = 1`.
  let R := D.riemannDomain.regularAt y
  let J := jacobian c.del t
  have del_mem (x) (hx : x ∈ R) (p) : c.del p x ∈ R := c.del_mem_regularAt p hx
  have inverse : 1 * J.det⁻¹ ∈ R := R.mul_mem R.one_mem ht.isUnitIn_det.inv_mem
  have clears (i j) : 1 * J i j ∈ R ∧ 1 * J⁻¹ i j ∈ R := by
    simpa [J] using pow_mul_jacobian_mem del_mem R.one_mem (by simpa using ht.mem) inverse i j
  simpa using (pow_mul_gradientJet_mem c.coordFun_mem_regularAt del_mem R.one_mem clears j a).1

end Chart

end HermitianDatum

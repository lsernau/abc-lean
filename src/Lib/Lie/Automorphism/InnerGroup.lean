import Lib.Chevalley.Witt.Lang
import Lib.Lie.Root.Frame
import Lib.LinearAlgebra.Nilpotent.MatrixExponential

/-!
# Exponentials of inner derivations are elementary automorphisms

This file shows that, for a semisimple Lie algebra, an automorphism `exp (ad a)` lies in the adjoint
group, also when `ad a` is not nilpotent. Here `L` is a Lie algebra structure on `ℤⁿ`, `K` is an
algebraically closed field of characteristic zero, and `𝕜` is a normed field embedded in `K`, such
as `ℝ` or `ℚ_p`. An automorphism is *elementary* if it is a product of exponentials `exp (ad e)`
with `ad e` nilpotent (`elementaryGroup`).

A matrix is *inner on* a semisimple subalgebra `𝔥` if it agrees on `𝔥` with an elementary
automorphism of `𝔥` (`innerGroup`); for the whole algebra this means elementary. If the Killing form
is nondegenerate, an automorphism `exp (ad a)` over `𝕜` is inner on each such `𝔥` over `K` that it
preserves and that `a` normalises (`IsKilling.map_mem_innerGroup_of_exp_eq`).
Let `a = s + e` be the Jordan decomposition. Then `exp (ad a)` differs from `exp (ad e)` by an
automorphism that fixes the centraliser of `s` pointwise. This fixes a Cartan subalgebra pointwise,
so it lies in the maximal torus, whose elements are elementary. The results are used in
`Lib.Hermitian.Automorphism.CocharacterConjugacy`, `Lib.Lie.Padic.NearIdentity` and
`New.Period.AlgebraicPoint.InnerMarking`.

Reference: Bourbaki, *Lie Groups and Lie Algebras*, Chapters 7–9, ch. VIII, section 'Automorphisms
of a semi-simple Lie algebra'.
-/

open Matrix Module.End NormedSpace Submodule

/-- If commuting matrices agree on a vector, so do their exponentials. Both exponentials are assumed
invertible, which ensures that their series converge. -/
theorem Matrix.exp_mulVec_eq_of_mulVec_eq {ι 𝕜 : Type} [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField 𝕜] [CharZero 𝕜] {A B : Matrix ι ι 𝕜}
    (unit : IsUnit (exp A)) (unit' : IsUnit (exp B)) (commute : Commute B A) {x}
    (agree : A *ᵥ x = B *ᵥ x) : exp A *ᵥ x = exp B *ᵥ x := by
  have powers (k : ℕ) : A ^ k *ᵥ x = B ^ k *ᵥ x := by
    -- The difference `B ^ k - A ^ k` is a left multiple of `B - A`.
    simpa [← mulVec_mulVec, sub_mulVec, agree, sub_eq_zero, eq_comm] using
      congr($(commute.geom_sum₂_mul k) *ᵥ x)
  exact (hasSum_exp_mulVec unit x).unique (by simpa only [powers] using hasSum_exp_mulVec unit' x)

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K]
  {𝔥 : Submodule K (Fin n → K)}

namespace IsSemisimpleSubalgebra

variable (h𝔥 : L.IsSemisimpleSubalgebra 𝔥) {g u : GL (Fin n) K}

/-- The matrices that are *inner on* the semisimple subalgebra `𝔥`: on `𝔥` they agree with a product
of exponentials `exp (ad e)`, `e ∈ 𝔥` with `ad e` nilpotent. Over an algebraically closed field
of characteristic zero these products give the adjoint group of `𝔥`. -/
def innerGroup : Subgroup (GL (Fin n) K) where
  carrier := {g | ∃ e ∈ L.elementaryGroup 𝔥, ∀ x ∈ 𝔥, e.1 *ᵥ x = g.1 *ᵥ x}
  one_mem' := ⟨1, one_mem _, fun _ _ ↦ rfl⟩
  mul_mem' := fun ⟨e, he, agrees⟩ ⟨e', he', agrees'⟩ ↦ ⟨e * e', mul_mem he he', fun x hx ↦ by
    simp only [Units.val_mul, ← mulVec_mulVec, ← agrees' x hx,
      agrees _ (mulVec_mem_of_mem_elementaryGroup h𝔥.ad_mem he' x hx)]⟩
  inv_mem' := fun {g} ⟨e, he, agrees⟩ ↦ ⟨e⁻¹, inv_mem he, fun x hx ↦
    (eq_inv_smul_iff (g := g)).2 <| (agrees _
      (mulVec_mem_of_mem_elementaryGroup h𝔥.ad_mem (inv_mem he) x hx)).symm.trans
      (smul_inv_smul e x)⟩

omit [CharZero K] in
/-- A matrix that is inner on the whole Lie algebra is elementary. -/
theorem innerGroup_le_of_eq_top (top : 𝔥 = ⊤) : h𝔥.innerGroup ≤ L.elementaryGroup ⊤ := by
  subst top
  rintro g ⟨e, he, agrees⟩
  rwa [← Units.ext (ext_iff_mulVec.2 (agrees · trivial))]

variable [IsAlgClosed K]

/-- **An automorphism that is elementary on a Cartan subalgebra is inner.** Let the automorphism `g`
preserve `𝔥` and agree, on a Cartan subalgebra `𝔰` of `𝔥`, with a product `u` of exponentials
`exp (ad a)` of nilpotent elements `a` that normalise `𝔥`. Then `g` is inner on `𝔥`. The field is
algebraically closed of characteristic zero. -/
theorem mem_innerGroup_of_eqOn_cartan (hg : g ∈ L.autGroup K) (stable : ∀ x ∈ 𝔥, g.1 *ᵥ x ∈ 𝔥)
    {𝔰} (cartan : L.IsCartanIn 𝔥 𝔰) (hu : u ∈ L.elementaryGroup 𝔥.normalizer)
    (agree : ∀ x ∈ 𝔰, g.1 *ᵥ x = u.1 *ᵥ x) : g ∈ h𝔥.innerGroup := by
  -- Take a frame with the Cartan subalgebra `𝔰`: an isomorphism `F.φ` onto `𝔥` from the Lie algebra
  -- `F.H` of a Chevalley basis. There `g` acts as an automorphism `t`, and `u` as an elementary
  -- automorphism `s`.
  obtain ⟨F, rfl⟩ := cartan.exists_cartan_eq h𝔥
  obtain ⟨t, ht, g_eq : g.1 * F.φ = F.φ * t.1⟩ := F.exists_mem_autGroup_restrict hg stable
  obtain ⟨s, hs, u_eq : u.1 * F.φ = F.φ * s.1⟩ := F.exists_restrict_mem_elementaryGroup hu
  -- Write `t = s r`. As `r` fixes the coweights, it lies in the torus of the Chevalley group.
  obtain ⟨r, rfl : s * r = t⟩ := mul_left_surjective s t
  have hr : r ∈ F.H.autGroup K := (mul_mem_cancel_left (elementaryGroup_le_autGroup hs)).1 ht
  have coweights (ν) : r.1 *ᵥ F.H.coweight K ν = F.H.coweight K ν :=
    mulVec_injective_of_isUnit s.isUnit <| F.injective <| by
      simpa [g_eq, u_eq] using agree (F.φ *ᵥ _) (F.coweight_mem_cartan ν)
  have torus : r ∈ F.H.torus K :=
    F.H.induces_one_iff.1 ⟨hr, fun ne ν ↦ not_imp_comm.1
      ((F.H.mulVec_coweight_eq_iff_apply_eq_zero hr).1 (coweights ν) _ _) ne⟩
  -- So `r` and `t` are elementary, and `t` lifts to an elementary automorphism of `𝔥`.
  obtain ⟨e, he, lifts⟩ := F.exists_elementary (mul_mem hs (F.H.torus_le_elementaryGroup torus))
  exact ⟨e, he, by simp [← F.range_eq, lifts, g_eq, -Units.val_mul]⟩

end IsSemisimpleSubalgebra

variable [IsAlgClosed K] (hL : L.IsKilling) {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {g : GL (Fin n) 𝕜} (hg : g ∈ L.autGroup 𝕜) {a : Fin n → 𝕜} (exp_eq : exp (L.ad 𝕜 a) = g)
  (φ : 𝕜 →+* K)
include hL hg exp_eq

/-- **Exponentials are elementary on semisimple subalgebras.** Let the Killing form be
nondegenerate, let `g = exp (ad a)` be an automorphism over the normed field `𝕜`, and let `φ` embed
`𝕜` in the algebraically closed field `K`. If a semisimple subalgebra `𝔥` over `K` is normalised by
`a` and preserved by `g`, then `g` is inner on `𝔥`. -/
theorem IsKilling.map_mem_innerGroup_of_exp_eq (h𝔥 : L.IsSemisimpleSubalgebra 𝔥)
    (ha : φ ∘ a ∈ 𝔥.normalizer) (stable : ∀ x ∈ 𝔥, g.1.map φ *ᵥ x ∈ 𝔥) :
    g.map φ ∈ h𝔥.innerGroup := by
  -- The Jordan parts `s` and `e` of `a` normalise `𝔥`, as `ad e` is a polynomial in `ad a`.
  obtain ⟨s, e, rfl, semisimple, nilpotent, polynomial, commute⟩ :=
    hL.exists_eq_isSemisimple_add_isNilpotent a
  have he : φ ∘ e ∈ 𝔥.normalizer := mulVec_mem_of_mem_adjoin_singleton
    (by simpa only [map_ad, Set.image_singleton] using map_mem_adjoin φ polynomial) ha
  have hs : φ ∘ s ∈ 𝔥.normalizer :=
    (add_mem_cancel_right he).1 (by simpa [Function.comp_def, Pi.add_def] using ha)
  have hu : (L.expAdUnit e).map φ ∈ L.elementaryGroup 𝔥.normalizer :=
    Set.mem_of_eq_of_mem (map_expAdUnit φ nilpotent) (expAdUnit_mem_elementaryGroup he)
  -- On the centraliser of `s` the maps `g` and `exp e` agree, also over `K`.
  have exp_e : exp (L.ad 𝕜 e) = L.expAdUnit e := by
    have zero : L.ad 𝕜 e ^ n = 0 := ad_pow_eq_zero nilpotent
    rw [val_expAdUnit_eq_sum zero, exp_eq_sum_of_pow_eq_zero 𝕜 zero]
  have agree (x) (hx : ⁅s, x⁆ = 0) : g.1 *ᵥ x = (L.expAdUnit e).1 *ᵥ x := by
    rw [← exp_eq, ← exp_e]
    exact exp_mulVec_eq_of_mulVec_eq (exp_eq ▸ g.isUnit) (by simp [exp_e])
      (commute_ad_of_lie_eq_zero commute) (by simp [add_mulVec, hx])
  have agree_map (x) (hx : ⁅φ ∘ s, x⁆ = 0) : g.1.map φ *ᵥ x = (L.expAdUnit e).1.map φ *ᵥ x := by
    let := φ.toAlgebra
    exact map_mulVec_eq_of_mem_piBaseChange (V := L.kerAd s) agree
      (by rwa [piBaseChange_ker, map_ad])
  -- This centraliser contains a Cartan subalgebra of `𝔥`.
  obtain ⟨F, central⟩ := h𝔥.exists_mem_centralizer_cartan hs (isSemisimple_ad_comp φ semisimple)
  exact h𝔥.mem_innerGroup_of_eqOn_cartan (IsHom.map hg φ) stable F.isCartanIn hu
    fun x hx ↦ agree_map x (central x hx)

end LieLattice

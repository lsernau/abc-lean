import Lib.Hermitian.Cusp.Reduction
import Lib.MixedDomain.Reduction.Basic

/-!
# Reduction theory for weakly special subdomains

Let `M` be a mixed Shimura datum and `U` a rational subalgebra whose complex span is normalised by
the Hodge cocharacter of a point `p` (`IsNormalizedBy`). The weakly special subdomain through `p` in
the direction of `U` is called a slice. Bounds are values `σ s` of a growth scale, in which a step
in `s` allows raising a bound to the power `σ.dim s`; `M` has size at most `σ.dim s`.

A slice is a fibre of a special subdomain of `M × M`, to which quantitative reduction theory
applies. The integral translates of a slice with small data that meet a Siegel set are fibres, over
one point, of special subdomains of small complexity, so there are few such translates
(`IsNormalizedBy.exists_finset_smul_slice_mem`). The degree bounds of
`Lib.MixedDomain.Model.Degree` use this count.

Reference: Gao, Towards the André–Oort conjecture for mixed Shimura varieties, 2017, Rem. 5.5; after
Pink, Arithmetical compactification of mixed Shimura varieties, 1990.
-/

open Matrix Module Set
open scoped Pointwise

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {U : LieSubalgebra ℚ (M.LieAlg ℚ)} {p : M.Point}

/-- **Few integral translates of a weakly special subdomain meet a Siegel set.** Let `U` be a Hodge
subalgebra at `p`, and `S` its weakly special subdomain through `p` (`slice`). Let `σ.dim s` bound
the datum, and let integer vectors with entries at most `σ s` span `U`. Then at most `σ (s + 350)`
of the translates `a • S` by integral automorphisms meet the Siegel set of size `σ s`; this is a
later term of the rapidly growing sequence `σ`. -/
theorem IsNormalizedBy.exists_finset_smul_slice_mem (hU : IsNormalizedBy U p) {σ : GrowthScale} {s}
    (size : M.SizeLE (σ.dim s)) (small : U.SpanSizeLE (σ s)) :
    ∃ I : Finset (Set M.Point), I.card ≤ σ (s + 350) ∧ ∀ a : M.Aut,
      ∀ q ∈ slice U p, a • q ∈ M.reducedSet (σ s) → a • slice U p ∈ I := by
  -- If no translate meets the Siegel set, there is nothing to count. Otherwise move `p` along the
  -- slice to a point with a translate `a' p` in the Siegel set.
  by_cases meets : ∃ a' : M.Aut, ∃ q ∈ slice U p, a' • q ∈ M.reducedSet (σ s)
  case neg => exact ⟨∅, by simp, fun a q hq reduced => absurd ⟨a, q, hq, reduced⟩ meets⟩
  obtain ⟨a', p, hp, reduced'⟩ := meets
  replace hU : IsNormalizedBy U p := hU.of_mem_slice hp
  rw [slice, ← Cocharacter.slice_eq_of_mem hp]
  -- The slices of `U` are the fibres of the special subdomain of `Δ`, the diagonal modulo `U`.
  let Δ := (Aut.toHom 1).projectionGraph U ⊤
  have fibre (x) : x ∈ slice U p ↔ p.pair x ∈ specialSubdomain Δ := by
    rw [Hom.pair_mem_specialSubdomain_projectionGraph_iff _ _ _ hU.mem (by simpa [Aut.toHom]),
      specialSubdomain_top]
    simpa [Aut.toHom, -mem_domain_iff] using (slice_subset_domain ·)
  have product : (M.prod M).SizeLE (σ.dim (s + 1)) := (size.prod size).mono (σ.two_mul_dim_le s)
  have Δ_small : Δ.SpanSizeLE (σ (s + 40)) := Hom.spanSizeLE_projectionGraph size size small
    (fun i j => by simpa [Aut.toHom] using (natAbs_one_apply_le i j).trans (σ.one_le s))
    Submodule.spanSizeLE_top
  -- Small subalgebras `R` for `M × M` are few. Take the fibres of their subdomains over `a' p`.
  let A := (fun R => {x | (a' • p).pair x ∈ specialSubdomain R}) ''
    {R : LieSubalgebra ℚ ((M.prod M).LieAlg ℚ) | R.SpanSizeLE (σ (s + 340))}
  have few : A.encard ≤ σ (s + 350) :=
    (encard_image_le ..).trans (encard_spanSizeLE_le (product.mono (by small)))
  obtain ⟨I, hI : ↑I = A⟩ := (finite_of_encard_le_coe few).exists_finset_coe
  refine ⟨I, by simpa [← hI] using few, fun a q hq reduced => hI.ge ?_⟩
  -- By reduction theory in `M × M`, the translate of the subdomain of `Δ` by `(a', a)` is that of
  -- a small `R`.
  have pair_reduced : a'.pair a • p.pair q ∈ (M.prod M).reducedSet (σ s) := by
    simpa only [Aut.pair_smul_pair] using pair_mem_reducedSet reduced' reduced
  obtain ⟨R, R_small, eq : specialSubdomain R = a'.pair a • specialSubdomain Δ⟩ :=
    exists_specialSubdomain_eq_smul (product.mono (by small)) Δ_small ((fibre q).1 hq)
      (reducedSet_mono (by small) pair_reduced)
  refine ⟨R, R_small, Set.ext <| (MulAction.surjective a).forall.2 fun x => ?_⟩
  rw [mem_ofPred, eq, ← Aut.pair_smul_pair, smul_mem_smul_set_iff, ← fibre, smul_mem_smul_set_iff]

/-- A point of the domain of norm at most `σ s` lies in the Siegel set of size `σ (s + 21)`. -/
theorem SizeLE.mem_reducedSet {σ : GrowthScale} {s} (size : M.SizeLE (σ.dim s)) (hp : p ∈ M.domain)
    (norm_le : ‖p‖ ≤ σ s) : p ∈ M.reducedSet (σ (s + 21)) := by
  obtain ⟨y_le, v_le, s_le⟩ := Point.norm_le_iff.1 norm_le
  exact ⟨M.pure.domainNormLE_subset_siegelSet_one size.pure.sizeIn ⟨hp, y_le⟩, by small,
    fun k => (Complex.abs_re_le_norm _).trans (by small)⟩

/-- A point of the domain lies in the Siegel set of size `σ s` for all large `s`. -/
theorem eventually_mem_reducedSet (hp : p ∈ M.domain) (σ : GrowthScale) :
    ∀ᶠ s in .atTop, p ∈ M.reducedSet (σ s) := by
  obtain ⟨r, size, norm_le⟩ := ((M.eventually_sizeLE σ).and (σ.eventually_le ‖p‖)).exists
  filter_upwards [Filter.eventually_ge_atTop (r + 21)] with s le
  exact reducedSet_mono (σ.mono le) (size.mem_reducedSet hp norm_le)

end PolarizedMixedDatum


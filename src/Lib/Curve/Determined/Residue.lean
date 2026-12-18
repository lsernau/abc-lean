import Lib.Curve.Determined.Forms
import Lib.Curve.Residue.Repartition

/-!
# Residues on a curve and on its copy

This file compares sums of residues on two plane curves over algebraically closed fields, whose
characteristics are zero or exceed the degree of the coordinate `x`. The curves form a pair
(`IsPlaneModelPair`): their equations are one polynomial of bounded size evaluated at two families
of constants, and the families satisfy the same integer equations of bounded size. Sizes are terms
`𝒮 s`, `𝒮 t` of a rapidly increasing sequence. Two constants or functions correspond if they are the
same fraction of bounded size in the constants and the coordinates `x`, `y` (`SameFraction`,
`SameFunction`).

For a function `η` and a constant `c`, let `r` be the sum of the residues of `η dx` at the places
where `x = c`. If `η`, `c`, `r` correspond to `η'`, `c'`, `r'`, then `r'` is the sum for `η'` and
`c'` on the second curve, provided `s + 920 ≤ t`; here `𝒮 s` bounds the curve and the fractions, and
`𝒮 t` the shared equations (`IsPlaneModelPair.fibreResidue_snd_eq_of_sameFraction`). By Serre
duality the value of the sum is characterised by the existence of a differential with prescribed
polar parts; this is a condition on orders at places, and these transfer. The result is used in
`New.Curves.CanonicalClass.ChangeOfField`.

Reference: cf. Grothendieck, EGA IV, 1966, §9; cf. van den Dries, Schmidt, Bounds in the theory of
polynomial rings over fields. A nonstandard approach, 1984.
-/

open IntermediateField Module MvPolynomial Set Size

namespace Curve

open Repartition

variable {k K k' K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K']
  [IsAlgClosed k] [IsFunctionField k K] [IsAlgClosed k'] [IsFunctionField k' K']
  {s t : ℕ} {A : Set (k × k')} {ξ : K × K} {ξ' : K' × K'}
  [IsTame k ξ.1] [IsTame k' ξ'.1]

/-- **Sums of residues pass to the second curve of a pair.** The two curves have one equation, of
degree and logarithmic height at most `𝒮 s`, in two families of constants that satisfy the same
integer equations of degree and logarithmic height at most `𝒮 t`. Let `r` be the sum of the residues
of `η dx` at the places of the first curve where `x = c`. Let `c`, `η` and `r` be quotients of
integer polynomials of degree and logarithmic height at most `𝒮 s` in the constants and (for `η`)
the coordinates, and let `c'`, `η'` and `r'` be the same quotients on the second curve. If
`s ≤ t - 920`, then `r'` is the sum of the residues of `η' dx` at the places of the second curve
where `x = c'`. The margin `920` pays for copying one function and the places. -/
theorem IsPlaneModelPair.fibreResidue_snd_eq_of_sameFraction (h : IsPlaneModelPair A s t ξ ξ')
    {c : k} {c' r' : k'} {η : K} {η' : K'}
    (hc : SameFraction 𝒮 A s c c') (hη : SameFunction A ξ ξ' s η η')
    (hr : SameFraction 𝒮 A s (fibreResidue ξ.1 c η) r') (le : s + 920 ≤ t := by omega) :
    fibreResidue ξ'.1 c' η' = r' := by
  -- The function `x` has the same degree `m` on both curves. Subtract a multiple of `1 / (x - c)`
  -- from `η` to get `g` with residue sum zero. Some `f dx` has the polar parts of `g dx` above `c`
  -- and no other poles.
  have degree_le := h.finrank_le le_rfl
  let g := η - (fibreResidue ξ.1 c η / finrank k⟮ξ.1⟯ K) • (ξ.1 - algebraMap k K c)⁻¹
  obtain ⟨f, polar⟩ : ∃ f, principal f - g • oneOn (fibre k ξ.1 c) ∈
      (divForm (diff k ξ.1)).boundedRepartitions := (fibreResidue_eq_iff h.transcendental.1).1 rfl
  let g' := η' - (r' / finrank k'⟮ξ'.1⟯ K') • (ξ'.1 - algebraMap k' K' c')⁻¹
  have hg : SameFunction A ξ ξ' (s + 10) g g' := by
    simp only [g, g', h.finrank_eq, Algebra.smul_def]
    corresponds
  -- The poles of `f` are poles of `g` or zeros of `dx`. So `f` has small degree.
  let D := (divForm (diff k ξ.1))⁺ + poles k g
  have form_le : divForm (diff k ξ.1) ≤ D := le_add_of_le_of_nonneg (le_posPart _) (poles_nonneg g)
  have g_mem : g ∈ D.sections :=
    Divisor.sections_mono (le_add_of_nonneg_left (posPart_nonneg _)) (mem_sections_poles g)
  have f_mem : f ∈ D.sections := by
    simpa using add_mem (Divisor.boundedRepartitions_mono form_le polar)
      ((Divisor.smul_oneOn_mem_boundedRepartitions (S := fibre k ξ.1 c)).2 fun P _ ↦ g_mem P)
  have deg : finrank k⟮f⟯ K ≤ 𝒮 (s + 30) := by
    zify
    grw [Divisor.finrank_le_deg (add_nonneg (posPart_nonneg _) (poles_nonneg g)) f_mem, map_add,
      h.deg_posPart_divForm_le, deg_poles_eq_finrank, h.finrank_le_of_sameFraction hg]
    norm_cast
    small
  -- The function `f` has a copy `f'`.
  obtain ⟨A', subset, enlarged, f', hf⟩ := h.exists_superset_sameFunction deg
  -- It has the polar parts of `g' dx`, as each place `P'` of the copy has a counterpart `P`.
  refine (fibreResidue_eq_iff h.transcendental.2).2 ⟨f', fun P' ↦ ?_⟩
  obtain ⟨P, order, same⟩ := enlarged.exists_place_valuation_eq (s + 60) P'
  replace hg := hg.enlarge subset le_rfl
  have mem_iff : P ∈ fibre k ξ.1 c ↔ P' ∈ fibre k' ξ'.1 c' := by
    rw [mem_fibre, mem_fibre, same (by corresponds)]
  have on_fibre : P.1 (f - g) = P'.1 (f' - g') := same (by corresponds)
  have off_fibre : P.1 f = P'.1 f' := same (by corresponds)
  -- The bound at `P` is for `f - g` on the fibre and for `f` off it.
  by_cases on : P ∈ fibre k ξ.1 c <;>
    simpa [on, ← mem_iff, on_fibre, off_fibre, order] using polar P

end Curve

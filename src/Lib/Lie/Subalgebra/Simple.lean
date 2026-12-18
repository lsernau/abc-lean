import Lib.Hermitian.Bracket
import Lib.Hermitian.Datum.Product
import Lib.LinearAlgebra.BaseChange.Basic
import Lib.Lie.Automorphism.ElementaryGroup
import Lib.Lie.Subalgebra.Semisimple

/-!
# Simple subalgebras and simple ideals

This file decomposes a semisimple Lie subalgebra into its simple ideals. Here `L` is a Lie algebra
structure on `ℤⁿ` (`LieLattice`), `K` is a field of characteristic zero, and subalgebras lie in
`Kⁿ`. A subalgebra `𝔥` is called semisimple if it is spanned by its brackets and the Killing form of
`Kⁿ` is nondegenerate on it; `L.proj 𝔥` is the orthogonal projection onto `𝔥` for that form.

A semisimple subalgebra is spanned by its simple ideals
(`IsSemisimpleSubalgebra.le_of_forall_isSimpleIdeal`), so has finitely many ideals. The main tool is
that an element normalising `𝔥` differs from its projection by an element of the centraliser of `𝔥`
(`IsSemisimpleSubalgebra.sub_proj_mem_centralizer`). Homomorphisms keep semisimple subalgebras, and
nilpotent elements of a semisimple algebra. The files on Cartan subalgebras and root systems use
these results.

Reference: Humphreys, Introduction to Lie Algebras and Representation Theory, 1972.
-/

open Matrix MulAction Submodule

noncomputable section

namespace LieLattice

variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]

/-- A simple subalgebra: a nonzero semisimple subalgebra whose only ideals are zero and itself. -/
structure IsSimpleSubalgebra (𝔥 : Submodule K (Fin n → K)) :
    Prop extends L.IsSemisimpleSubalgebra 𝔥 where
  ne_bot : 𝔥 ≠ ⊥
  /-- Every ideal of `𝔥` is zero or `𝔥`. -/
  eq_bot_or_eq : ∀ V : Submodule K _, V.IsIdeal 𝔥 → V = ⊥ ∨ V = 𝔥

/-- The subspace `𝔥` is a simple ideal of `𝔩`: a simple subalgebra that is an ideal of `𝔩`. -/
structure IsSimpleIdeal (𝔩 𝔥 : Submodule K (Fin n → K)) :
    Prop extends L.IsSimpleSubalgebra 𝔥, 𝔥.IsIdeal 𝔩

variable {L} {𝔥 𝔨 𝔩 V : Submodule K (Fin n → K)} {μ a : Fin n → K} {g : GL (Fin n) K}

/-! ### Centralisers and homomorphisms -/

/-- A homomorphism maps the centraliser of `V` into that of the image of `V`. -/
theorem IsHom.map_centralizer_le {m : ℕ} {L' : LieLattice m} {φ} (hom : L.IsHom L' φ) :
    V.centralizer.map φ.mulVecLin ≤ (V.map φ.mulVecLin).centralizer := by
  grw [le_transporter, hom.bracket_map, le_transporter.1 le_rfl, Submodule.map_bot]

/-- If `ν` and `μ` act alike on `𝔥`, so do their images under the elementary group of `𝔥`, which
fixes `ν - μ`. -/
theorem mulVec_sub_mem_centralizer {ν} (hg : g ∈ L.elementaryGroup 𝔥)
    (acts : ν - μ ∈ 𝔥.centralizer) : g.1 *ᵥ ν - g.1 *ᵥ μ ∈ 𝔥.centralizer := by
  rwa [← mulVec_sub, mulVec_eq_self_of_mem_centralizer hg acts]

/-! ### The projection onto a semisimple subalgebra -/

/-- An isomorphism `g`, being an isometry of the Killing forms, conjugates the orthogonal projection
onto `V` to that onto `g V`. -/
theorem conj_proj {L' : LieLattice n} (hg : L.IsHom L' g.1) (V : Submodule K (Fin n → K)) :
    ConjAct.toConjAct g • L.proj V = L'.proj (V.map g.1.mulVecLin) :=
  (Units.mul_inv_eq_iff_eq_mul g).2 <| semiconjBy_orthogonalProj one_ne_zero
    ((hg.transpose_mul_killing_mul g.isUnit).trans (one_smul ..).symm) rfl

/-- An automorphism that maps `V` into itself commutes with the orthogonal projection onto `V`. -/
theorem commute_proj (hg : g ∈ L.autGroup K) (keeps : V ≤ V.comap g.1.mulVecLin) :
    Commute g.1 (L.proj V) :=
  (Units.mul_inv_eq_iff_eq_mul g).1 <|
    (conj_proj hg V).trans (by rw [map_mulVecLin_eq_self_of_mapsTo keeps])

/-- If `a` normalises `V`, then `exp (ad a)` keeps `V`, so commutes with the projection onto it. -/
theorem commute_expAdUnit_proj (ha : a ∈ V.normalizer) : Commute (L.expAdUnit a).1 (L.proj V) :=
  commute_proj expAdUnit_mem_autGroup
    (mulVec_mem_of_mem_elementaryGroup le_rfl (expAdUnit_mem_elementaryGroup ha))

namespace IsSemisimpleSubalgebra

variable (h𝔥 : L.IsSemisimpleSubalgebra 𝔥)
include h𝔥

/-- An element of a semisimple subalgebra that centralises the subalgebra is zero. -/
theorem eq_zero_of_mem_centralizer (mem : μ ∈ 𝔥) (central : μ ∈ 𝔥.centralizer) : μ = 0 :=
  h𝔥.disjoint_centralizer.le_bot ⟨mem, central⟩

/-- If `ν` lies in the semisimple subalgebra `𝔥` and `μ - ν` centralises `𝔥`, then `ν` is the
orthogonal projection of `μ` onto `𝔥`. -/
theorem orthogonalProj_eq_of_sub_mem_centralizer {ν} (mem : ν ∈ 𝔥)
    (central : μ - ν ∈ 𝔥.centralizer) : L.proj 𝔥 *ᵥ μ = ν :=
  h𝔥.nondegenerate.orthogonalProj_eq_iff.2 ⟨mem, h𝔥.centralizer_le_killingPerp central⟩

/-- An element that centralises a semisimple subalgebra `𝔥` has projection zero onto `𝔥`. -/
theorem proj_eq_zero (central : μ ∈ 𝔥.centralizer) : L.proj 𝔥 *ᵥ μ = 0 :=
  h𝔥.nondegenerate.orthogonalProj_eq_zero_iff.2 (h𝔥.centralizer_le_killingPerp central)

variable (normalizes : μ ∈ 𝔥.normalizer)
include normalizes

/-- If `μ` normalises the semisimple subalgebra `𝔥`, then `μ` minus its orthogonal projection onto
`𝔥` centralises `𝔥`. -/
theorem sub_proj_mem_centralizer : μ - L.proj 𝔥 *ᵥ μ ∈ 𝔥.centralizer :=
  L.sub_proj_mem_centralizer h𝔥.nondegenerate normalizes h𝔥.ad_mem

/-- An element that normalises a semisimple subalgebra `𝔥` is the sum of an element of `𝔥` and an
element of the centraliser of `𝔥`. -/
theorem exists_sub_mem_centralizer : ∃ ν ∈ 𝔥, μ - ν ∈ 𝔥.centralizer :=
  ⟨_, orthogonalProj_mem μ, h𝔥.sub_proj_mem_centralizer normalizes⟩

/-- An element that normalises a semisimple subalgebra `𝔥` and has projection zero onto `𝔥`
centralises `𝔥`. -/
theorem mem_centralizer_of_proj_eq_zero (zero : L.proj 𝔥 *ᵥ μ = 0) : μ ∈ 𝔥.centralizer := by
  simpa [zero] using h𝔥.sub_proj_mem_centralizer normalizes

/-- Let `p` be the orthogonal projection onto the semisimple subalgebra `𝔥`, and let `μ` normalise
`𝔥`. Then `p [μ, x] = [p μ, p x]`, since `p` commutes with `ad μ` and `μ` acts on `𝔥` as `p μ`. -/
theorem proj_mulVec_lie (x : Fin n → K) : L.proj 𝔥 *ᵥ ⁅μ, x⁆ = ⁅L.proj 𝔥 *ᵥ μ, L.proj 𝔥 *ᵥ x⁆ :=
  (orthogonalProj_ad_comm normalizes x).trans <|
    lie_eq_of_sub_mem_centralizer (h𝔥.sub_proj_mem_centralizer normalizes) (orthogonalProj_mem x)

/-- Let `μ` and `V` normalise the semisimple subalgebra `𝔥`, and let only zero in `𝔥` commute with
`V`. If the brackets of `μ` with `V` centralise `𝔥`, so does `μ`: its projection commutes with
`V`. -/
theorem mem_centralizer_of_lie_mem (keeps : V ≤ 𝔥.normalizer) (free : Disjoint 𝔥 V.centralizer)
    (brackets : ∀ a ∈ V, ⁅a, μ⁆ ∈ 𝔥.centralizer) : μ ∈ 𝔥.centralizer := by
  have commutes : L.proj 𝔥 *ᵥ μ ∈ V.centralizer := mem_centralizer_iff.2 fun a ha ↦ by
    rw [← orthogonalProj_ad_comm (keeps ha)]
    exact h𝔥.proj_eq_zero (brackets a ha)
  exact h𝔥.mem_centralizer_of_proj_eq_zero normalizes
    (free.le_bot ⟨orthogonalProj_mem μ, commutes⟩)

omit normalizes

/-- If the semisimple subalgebra `𝔥` is an ideal of `V`, then `V` is the sum of `𝔥` and of the
centraliser of `𝔥` in `V`, the complementary ideal. -/
theorem le_sup_inf_centralizer (ideal : 𝔥.IsIdeal V) : V ≤ 𝔥 ⊔ V ⊓ 𝔥.centralizer := by
  rw [inf_comm, ← sup_inf_assoc_of_le _ ideal.le,
    ← normalizer_eq_sup_centralizer h𝔥.nondegenerate h𝔥.ad_mem]
  exact le_inf ideal.normalizes le_rfl

/-- An element that normalises a semisimple subalgebra `𝔥` normalises every ideal `V` of `𝔥`, since
`𝔥` and its centraliser do. -/
theorem normalizer_le_of_isIdeal (hV : V.IsIdeal 𝔥) : 𝔥.normalizer ≤ V.normalizer :=
  (normalizer_eq_sup_centralizer h𝔥.nondegenerate h𝔥.ad_mem).trans_le
    (sup_centralizer_le_normalizer hV.normalizes hV.le)

/-- An ideal `V` of a semisimple ideal `𝔥` of `U` is an ideal of `U`. -/
theorem isIdeal_trans {U} (hV : V.IsIdeal 𝔥) (ideal : 𝔥.IsIdeal U) : V.IsIdeal U :=
  ⟨hV.le.trans ideal.le, ideal.normalizes.trans (h𝔥.normalizer_le_of_isIdeal hV)⟩

end IsSemisimpleSubalgebra

/-! ### Simple ideals -/

/-- A simple subalgebra `𝔥` is contained in every subspace stable under `ad 𝔥` that has nonzero
intersection with `𝔥`. -/
theorem IsSimpleSubalgebra.le_of_not_disjoint (h𝔥 : L.IsSimpleSubalgebra 𝔥)
    (stable : 𝔥 ≤ V.normalizer)
    (meets : ¬ Disjoint 𝔥 V) : 𝔥 ≤ V :=
  inf_eq_left.1 <|
    (h𝔥.eq_bot_or_eq _ (h𝔥.ad_mem.isIdeal_inf stable)).resolve_left (mt disjoint_iff.2 meets)

/-- A simple subalgebra is not abelian. -/
theorem IsSimpleSubalgebra.not_le_centralizer (h𝔥 : L.IsSimpleSubalgebra 𝔥) : ¬ 𝔥 ≤ 𝔥.centralizer :=
  mt h𝔥.disjoint_centralizer.eq_bot_of_le h𝔥.ne_bot

/-- An ideal `V` of `𝔩` contains every simple ideal of `𝔩` that it does not centralise. -/
theorem IsSimpleIdeal.le_of_not_le_centralizer (h𝔥 : L.IsSimpleIdeal 𝔩 𝔥) (hV : V.IsIdeal 𝔩)
    (moves : ¬ V ≤ 𝔥.centralizer) : 𝔥 ≤ V :=
  h𝔥.le_of_not_disjoint (h𝔥.le.trans hV.normalizes) fun disjoint ↦ moves fun a ha ↦
    mem_centralizer_iff'.2 fun b hb ↦ disjoint.le_bot
      ⟨h𝔥.normalizes (hV.le ha) b hb, lie_mem_comm.1 (hV.normalizes (h𝔥.le hb) a ha)⟩

/-- A simple ideal of a semisimple ideal `V` of `𝔩` is a simple ideal of `𝔩`. -/
theorem IsSimpleIdeal.trans (h𝔥 : L.IsSimpleIdeal V 𝔥) (hV : L.IsSemisimpleSubalgebra V)
    (ideal : V.IsIdeal 𝔩) : L.IsSimpleIdeal 𝔩 𝔥 :=
  ⟨h𝔥.toIsSimpleSubalgebra, hV.isIdeal_trans h𝔥.toIsIdeal ideal⟩

/-- Distinct simple ideals commute. -/
theorem IsSimpleIdeal.le_centralizer (h𝔥 : L.IsSimpleIdeal 𝔩 𝔥) (h𝔨 : L.IsSimpleIdeal 𝔩 𝔨)
    (ne : 𝔨 ≠ 𝔥) : 𝔨 ≤ 𝔥.centralizer :=
  -- Otherwise each contains the other.
  by_contra fun moves ↦ ne <| le_antisymm
    (h𝔨.le_of_not_le_centralizer h𝔥.toIsIdeal (mt le_transporter_comm.1 moves))
    (h𝔥.le_of_not_le_centralizer h𝔨.toIsIdeal moves)

variable [CharZero K]

namespace IsSemisimpleSubalgebra

variable (h𝔩 : L.IsSemisimpleSubalgebra 𝔩)
include h𝔩

/-- A semisimple subalgebra is spanned by its simple ideals: a subspace that contains them all
contains the subalgebra. -/
theorem le_of_forall_isSimpleIdeal (le : ∀ 𝔥, L.IsSimpleIdeal 𝔩 𝔥 → 𝔥 ≤ V) : 𝔩 ≤ V := by
  -- By induction `V` contains the proper ideals.
  induction 𝔩 using WellFoundedLT.induction with | _ 𝔩 ih => ?_
  have proper {U} (hU : IsIdeal U 𝔩) (ne : U ≠ 𝔩) : U ≤ V := ih U (hU.le.lt_of_ne ne)
    (h𝔩.of_isIdeal hU) fun 𝔥 h𝔥 ↦ le 𝔥 (h𝔥.trans (h𝔩.of_isIdeal hU) hU)
  -- Suppose that it does not contain `𝔩`. Then `𝔩` is not simple, so has a proper ideal `U ≠ 0`.
  by_contra not_le
  obtain ⟨U, hU, ne_bot, ne⟩ : ∃ U, IsIdeal U 𝔩 ∧ U ≠ ⊥ ∧ U ≠ 𝔩 := by
    contrapose! not_le with simple
    obtain rfl | ne := eq_or_ne 𝔩 ⊥
    · exact bot_le
    · exact le 𝔩 ⟨⟨h𝔩, ne, fun U hU ↦ or_iff_not_imp_left.2 (simple U hU)⟩, le_rfl, h𝔩.ad_mem⟩
  -- It is the sum of `U` and the complementary ideal, which is proper as `U` is not abelian.
  have ideal : (𝔩 ⊓ U.centralizer).IsIdeal 𝔩 :=
    h𝔩.ad_mem.isIdeal_inf (hU.normalizes.trans normalizer_le_normalizer_centralizer)
  have rest : 𝔩 ⊓ U.centralizer ≤ V := proper ideal fun eq ↦
    ne_bot (h𝔩.eq_bot_of_le_centralizer hU (hU.le.trans (inf_eq_left.1 eq)))
  exact not_le (((h𝔩.of_isIdeal hU).le_sup_inf_centralizer hU).trans (sup_le (proper hU ne) rest))

/-- A semisimple subalgebra has finitely many ideals. -/
theorem finite_ideals : {V | IsIdeal V 𝔩}.Finite := by
  -- A simple ideal commutes with the others. So they are independent, and finite in number.
  have simple : {𝔥 | L.IsSimpleIdeal 𝔩 𝔥}.Finite := WellFoundedGT.finite_of_sSupIndep fun 𝔥 h𝔥 ↦
    h𝔥.disjoint_centralizer.mono_right (sSup_le fun 𝔨 h𝔨 ↦ h𝔥.le_centralizer h𝔨.1 h𝔨.2)
  -- An ideal `V` is the sum of its simple ideals.
  refine (simple.finite_subsets.image sSup).subset fun V ideal ↦ ?_
  have hV := h𝔩.of_isIdeal ideal
  let 𝒮 := {𝔥 | L.IsSimpleIdeal V 𝔥}
  exact ⟨𝒮, fun 𝔥 h𝔥 ↦ h𝔥.trans hV ideal, le_antisymm (sSup_le fun 𝔥 (h𝔥 : 𝔥 ∈ 𝒮) ↦ h𝔥.le)
    (hV.le_of_forall_isSimpleIdeal fun 𝔥 (h𝔥 : 𝔥 ∈ 𝒮) ↦ le_sSup h𝔥)⟩

/-- An element of a semisimple subalgebra that commutes with each simple ideal is zero. -/
theorem eq_zero_of_forall_isSimpleIdeal (mem : a ∈ 𝔩)
    (kills : ∀ 𝔥, L.IsSimpleIdeal 𝔩 𝔥 → a ∈ 𝔥.centralizer) : a = 0 :=
  -- The kernel of `ad a` contains all simple ideals.
  h𝔩.eq_zero_of_mem_centralizer mem
    (h𝔩.le_of_forall_isSimpleIdeal (V := (L.ad K a).mulVecLin.ker) kills)

/-! ### Images of semisimple subalgebras -/

/-- The image of a semisimple subalgebra under a homomorphism is semisimple. -/
theorem map {m : ℕ} {L' : LieLattice m} {φ : Matrix (Fin m) (Fin n) K} (hom : L.IsHom L' φ) :
    L'.IsSemisimpleSubalgebra (𝔩.map φ.mulVecLin) := by
  -- The radical `R` of the Killing form on the image `W` is the image of an ideal `I`, so it is
  -- spanned by its brackets; being isotropic, it is zero by Cartan's criterion.
  let W := 𝔩.map φ.mulVecLin
  have perfect : ⁅W, W⁆ = W := by rw [hom.bracket_map, h𝔩.perfect]
  let I := 𝔩 ⊓ (L'.killingPerp W).comap φ.mulVecLin
  have ideal : I.IsIdeal 𝔩 := h𝔩.ad_mem.isIdeal_inf fun a ha ↦ comap_transporter_le hom.mulVec_lie
    fun _ ↦ lie_mem_killingPerp (lie_le_iff.1 perfect.le _ ⟨a, ha, rfl⟩)
  let R := W ⊓ L'.killingPerp W
  have radical : ⁅R, R⁆ = R := by
    rw [show R = I.map φ.mulVecLin from map_inf_eq_map_inf_comap, hom.bracket_map,
      (h𝔩.of_isIdeal ideal).perfect]
  have zero : R = ⊥ :=
    eq_bot_of_le_killingPerp radical (inf_le_right.trans (killingPerp_antitone inf_le_left))
  exact ⟨perfect, disjoint_iff.2 zero⟩

/-! ### Nilpotent elements -/

/-- Let the Killing form be nondegenerate. A nilpotent element `a` of a semisimple subalgebra is an
eigenvector: `[x, a] = a` for some `x` in the subalgebra. -/
theorem exists_lie_eq_self (hL : L.IsKilling) (ha : a ∈ 𝔩) (nilpotent : IsNilpotent (L.ad K a)) :
    ∃ x ∈ 𝔩, ⁅x, a⁆ = a := by
  -- Being orthogonal to its centraliser, `a` is some `[a, c]`. Project `-c` to `𝔩`.
  obtain ⟨c, eigen⟩ : ∃ c, ⁅a, c⁆ = a := exists_lie_eq_of_killing_eq_zero hL fun b hb ↦
    killing_eq_zero_of_isNilpotent nilpotent (lie_eq_zero_comm.1 hb)
  refine ⟨L.proj 𝔩 *ᵥ -c, orthogonalProj_mem _, ?_⟩
  rw [← lie_skew, ← orthogonalProj_ad_comm (h𝔩.ad_mem a ha), lie_neg, eigen, mulVec_neg, neg_neg,
    h𝔩.nondegenerate.orthogonalProj_eq_self_iff.2 ha]

end IsSemisimpleSubalgebra

variable {n' : ℕ} {L' : LieLattice n'} {φ : Matrix (Fin n') (Fin n) K} (hom : L.IsHom L' φ)
  (hL : L.IsKilling)
include hom hL

/-- Let `φ` be a homomorphism from a Lie algebra with nondegenerate Killing form. If `ad x` is
nilpotent, so is `ad (φ x)`. The reason is that `[h, x] = x` for some `h`. -/
theorem IsHom.isNilpotent_ad {x : Fin n → K} (nilpotent : IsNilpotent (L.ad K x)) :
    IsNilpotent (L'.ad K (φ *ᵥ x)) := by
  obtain ⟨h, -, eq⟩ := hL.isSemisimpleSubalgebra_top.exists_lie_eq_self hL trivial nilpotent
  exact isNilpotent_ad_of_lie_eq_smul (h := φ *ᵥ h) one_ne_zero (by simp [← hom.mulVec_lie, eq])

/-- Let `φ` be a homomorphism from a Lie algebra with nondegenerate Killing form. For every `g` in
the elementary group of a subspace `V` there is `g'` in that of `φ V` with `g' φ = φ g`. -/
theorem IsHom.exists_mem_elementaryGroup (hg : g ∈ L.elementaryGroup V) :
    ∃ g' ∈ L'.elementaryGroup (V.map φ.mulVecLin), g'.1 * φ = φ * g.1 := by
  refine elementaryGroup_induction ?_ ⟨1, one_mem _, by simp⟩ ?_ hg
  · intro x hx nilpotent
    exact ⟨_, expAdUnit_mem_elementaryGroup ⟨x, hx, rfl⟩,
      expAdUnit_mul_eq_mul (hom.isNilpotent_ad hL nilpotent) nilpotent (hom x).symm⟩
  · rintro g k ⟨g', g_mem, g_eq⟩ ⟨k', k_mem, k_eq⟩
    exact ⟨_, mul_mem g_mem k_mem, by simp [← Matrix.mul_assoc φ, ← g_eq, Matrix.mul_assoc, k_eq]⟩

/-- A homomorphism `φ` from a Lie algebra with nondegenerate Killing form preserves conjugacy:
vectors conjugate under the elementary group of `V` have images conjugate under that of each
`U ⊇ φ V`. -/
theorem IsHom.mulVec_mem_orbit {x x' : Fin n → K}
    (conj : x' ∈ orbit (L.elementaryGroup V) x) {U} (le : V.map φ.mulVecLin ≤ U) :
    φ *ᵥ x' ∈ orbit (L'.elementaryGroup U) (φ *ᵥ x) := by
  obtain ⟨⟨g, hg⟩, rfl : g.1 *ᵥ x = x'⟩ := conj
  obtain ⟨g', hg', eq⟩ := hom.exists_mem_elementaryGroup hL hg
  exact ⟨⟨g', elementaryGroup_mono le hg'⟩, show g'.1 *ᵥ _ = _ by simp [eq]⟩

end LieLattice

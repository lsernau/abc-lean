import Lib.Lie.Nilpotent.Engel
import Lib.Lie.Nilpotent.Neutral

/-!
# Semisimple subalgebras

This file defines the semisimple subalgebras of a Lie algebra `𝔤 = Kⁿ` with integer structure
constants, over a field of characteristic zero, by the Killing form of `𝔤`. A subalgebra is
semisimple (`IsSemisimpleSubalgebra`) if it is spanned by its brackets and the Killing form of `𝔤`
is nondegenerate on it.

A subalgebra `𝔥` on which the Killing form is nondegenerate is the sum of its centre and the
semisimple `[𝔥, 𝔥]` (`reductive_of_nondegenerateOn`), since central elements of `[𝔥, 𝔥]` are
nilpotent. A semisimple subalgebra has no nonzero abelian ideal, so it is semisimple in the usual
sense, and its ideals are semisimple (`IsSemisimpleSubalgebra.of_isIdeal`). Indeed
the brackets with an abelian ideal are nilpotent, because their powers have trace zero; so they
are orthogonal to the subalgebra, and vanish. By Cartan's criterion a subalgebra spanned by its
brackets on which the Killing form vanishes is zero (`eq_bot_of_le_killingPerp`). If the Killing
form is nondegenerate, `𝔤` itself is semisimple (`IsKilling.isSemisimpleSubalgebra_top`).
`Lib.Lie.Subalgebra.Simple` builds on these results.

Reference: Humphreys, Introduction to Lie Algebras and Representation Theory, 1972 (Cartan's
criterion); Bourbaki, Groupes et algèbres de Lie, I §6.4.
-/

open Matrix Submodule

namespace LieLattice

variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]

/-- A semisimple subalgebra of `𝔤`: a subspace that equals the span of its brackets, and on which
the Killing form of `𝔤` is nondegenerate. -/
structure IsSemisimpleSubalgebra (𝔩 : Submodule K (Fin n → K)) : Prop where
  /-- The subspace is closed under the bracket and is spanned by its brackets. -/
  perfect : ⁅𝔩, 𝔩⁆ = 𝔩
  /-- The Killing form of the ambient algebra is nondegenerate on it. -/
  nondegenerate : (L.killing K).NondegenerateOn 𝔩

variable {L} {𝔥 𝔩 V : Submodule K (Fin n → K)}

/-- A semisimple subalgebra is closed under the bracket. -/
theorem IsSemisimpleSubalgebra.ad_mem (h𝔩 : L.IsSemisimpleSubalgebra 𝔩) : 𝔩.IsSubalgebra :=
  lie_le_iff.1 h𝔩.perfect.le

/-- A semisimple subalgebra inside `𝔥` lies in `[𝔥, 𝔥]`, as it is its own derived algebra. -/
theorem IsSemisimpleSubalgebra.le_lie (h𝔩 : L.IsSemisimpleSubalgebra 𝔩) (le : 𝔩 ≤ 𝔥) : 𝔩 ≤ ⁅𝔥, 𝔥⁆ :=
  h𝔩.perfect.ge.trans (lie_mono le le)

open LieAlgebra LieModule in
/-- **A consequence of Cartan's criterion.** A subspace `V` with `[V, V] = V`, on which the Killing
form of `𝔤` vanishes, is zero. -/
theorem eq_bot_of_le_killingPerp [CharZero K] (perfect : ⁅V, V⁆ = V)
    (isotropic : V ≤ L.killingPerp V) : V = ⊥ := by
  -- As a Lie algebra `𝔳` on its own, it equals its derived algebra `𝔡`, whose image holds `[V, V]`.
  let 𝔳 := IsSubalgebra.toLieSubalgebra (lie_le_iff.1 perfect.le)
  let 𝔡 := derivedSeries K 𝔳 1
  have image : ⁅V, V⁆ ≤ 𝔡.toSubmodule.map 𝔳.incl.toLinearMap := lie_le_iff.2 fun a ha b hb ↦
    ⟨_, LieSubmodule.lie_mem_lie (x := ⟨a, ha⟩) (m := ⟨b, hb⟩) trivial trivial, rfl⟩
  have derived : 𝔡 = ⊤ :=
    top_unique fun a _ ↦ V.injective_subtype.mem_set_image.1 (image (perfect.ge a.2))
  -- By Cartan's criterion `𝔡` acts nilpotently on `𝔤`.
  have acts : LieModule.IsNilpotent 𝔡 (Fin n → K) :=
    isNilpotent_derivedSeries_of_traceForm_eq_zero <| LinearMap.ext₂ fun a b ↦
      (killingForm_eq a.1 b.1).trans (mem_killingPerp.1 (isotropic b.2) _ a.2)
  -- So `𝔳` is nilpotent by Engel's theorem. If it were not zero, it would exceed `𝔡`.
  have nilpotent : LieRing.IsNilpotent 𝔳 := (LieAlgebra.isNilpotent_iff_forall (R := K)).2 fun a ↦
    𝔳.isNilpotent_ad_of_isNilpotent_ad
      ((isNilpotent_iff_forall' (R := K)).1 acts ⟨a, derived.ge trivial⟩)
  by_contra ne
  have : Nontrivial 𝔳 := nontrivial_iff_ne_bot.2 ne
  exact (derivedSeries_lt_top_of_solvable K 𝔳).ne derived

/-- Let no nonzero vector of the subalgebra `V` be orthogonal to `𝔩`, and let `[V, 𝔩] ≤ 𝔥`. Then a
vector of `V` orthogonal to `𝔥` is central in `V`: its brackets with `V` are orthogonal to `𝔩`. -/
theorem inf_killingPerp_le_centralizer (hV : V.IsSubalgebra)
    (regular : Disjoint V (L.killingPerp 𝔩))
    (into : V ≤ 𝔩.transporter 𝔥) : V ⊓ L.killingPerp 𝔥 ≤ V.centralizer := fun x ⟨hx, perp⟩ ↦
  mem_centralizer_iff.2 fun a ha ↦
    regular.le_bot ⟨hV a ha x hx, lie_mem_killingPerp (into ha) perp⟩

/-- **A subalgebra on which the Killing form is nondegenerate is reductive**: it is the sum of its
centre and the semisimple `[𝔥, 𝔥]`. -/
theorem reductive_of_nondegenerateOn [CharZero K] (h𝔥 : 𝔥.IsSubalgebra)
    (regular : (L.killing K).NondegenerateOn 𝔥) :
    L.IsSemisimpleSubalgebra ⁅𝔥, 𝔥⁆ ∧ 𝔥 ≤ ⁅𝔥, 𝔥⁆ ⊔ 𝔥.centralizer := by
  -- What is orthogonal to `D = [𝔥, 𝔥]` is central, as its brackets are orthogonal to `𝔥`.
  let D := ⁅𝔥, 𝔥⁆
  have le : D ≤ 𝔥 := lie_le_iff.2 h𝔥
  have central : 𝔥 ⊓ L.killingPerp D ≤ 𝔥.centralizer :=
    inf_killingPerp_le_centralizer h𝔥 regular (le_transporter.2 le_rfl)
  -- A central element of `D` is nilpotent, so orthogonal to `𝔥`, so zero: the Killing form is
  -- nondegenerate on `D`.
  have nondegenerate : (L.killing K).NondegenerateOn D := disjoint_def.2 fun x hx perp ↦
    have commutes : x ∈ 𝔥.centralizer := central ⟨le hx, perp⟩
    regular.le_bot ⟨le hx, mem_killingPerp.2 fun a ha ↦ killing_eq_zero_of_isNilpotent
      (isNilpotent_ad_of_mem_bracket hx commutes) (mem_centralizer_iff.1 commutes a ha)⟩
  -- So `𝔥` is the sum of `D` and its orthogonal complement, which is central.
  have split : 𝔥 ≤ D ⊔ 𝔥.centralizer := by
    grw [← central, inf_comm, ← sup_inf_assoc_of_le _ le, nondegenerate.isCompl.sup_eq_top,
      top_inf_eq]
  -- Hence `[𝔥, D]` lies in `[D, D]`, and then so does `[𝔥, 𝔥]`.
  have once : 𝔥 ≤ D.transporter ⁅D, D⁆ :=
    split.trans (sup_le (le_transporter.2 le_rfl) (transporter_mono le bot_le))
  have twice : 𝔥 ≤ 𝔥.transporter ⁅D, D⁆ :=
    split.trans (sup_le (le_transporter_comm.1 once) (transporter_mono le_rfl bot_le))
  exact ⟨⟨(lie_mono le le).antisymm (le_transporter.1 twice), nondegenerate⟩, split⟩

/-- **A criterion for semisimplicity.** Let `V` be an ideal of `𝔩` without centre, and let no
nonzero vector of `V` be orthogonal to `𝔩`. Then `V` is semisimple. For a subalgebra `V` one may
take `V` itself or its normaliser for `𝔩`. -/
theorem _root_.Submodule.IsIdeal.isSemisimpleSubalgebra [CharZero K] (ideal : V.IsIdeal 𝔩)
    (centerless : Disjoint V V.centralizer) (regular : Disjoint V (L.killingPerp 𝔩)) :
    L.IsSemisimpleSubalgebra V := by
  -- If `x ∈ V` is orthogonal to `V`, its brackets with `V` are orthogonal to `𝔩`. So `x` is
  -- central.
  have hV := ideal.isSubalgebra
  have central : V ⊓ L.killingPerp V ≤ V.centralizer :=
    inf_killingPerp_le_centralizer hV regular (le_transporter_comm.1 ideal.normalizes)
  have nondegenerate : (L.killing K).NondegenerateOn V :=
    disjoint_iff_inf_le.2 (centerless inf_le_left central)
  -- So `V` lies in `[V, V] + Z(V)`. It misses `Z(V)`, so it is `[V, V]`.
  have perfect : ⁅V, V⁆ = V := eq_of_le_of_inf_le_of_le_sup (lie_le_iff.2 hV)
    (centerless.le_bot.trans bot_le) (reductive_of_nondegenerateOn hV nondegenerate).2
  exact ⟨perfect, nondegenerate⟩

/-- A semisimple subalgebra remains semisimple after extension of scalars. -/
theorem IsSemisimpleSubalgebra.piBaseChange {F : Type} [Field F] [Algebra F K]
    {W : Submodule F (Fin n → F)} (hW : L.IsSemisimpleSubalgebra W) :
    L.IsSemisimpleSubalgebra (W.piBaseChange K) where
  perfect := by rw [bracket_piBaseChange, hW.perfect]
  nondegenerate := nondegenerateOn_piBaseChange hW.nondegenerate K

namespace IsSemisimpleSubalgebra

variable (h𝔩 : L.IsSemisimpleSubalgebra 𝔩)
include h𝔩

/-- A semisimple subalgebra is orthogonal to its centraliser, since it is spanned by brackets. -/
theorem centralizer_le_killingPerp : 𝔩.centralizer ≤ L.killingPerp 𝔩 := fun _ central ↦
  mem_killingPerp.2 fun _ hx ↦ (dotProduct_killing_mulVec_eq_trace ..).trans <|
    trace_ad_mul_eq_zero_of_commute (h𝔩.perfect.ge hx) fun a ha ↦
      commute_ad_of_lie_eq_zero (mem_centralizer_iff.1 central a ha)

/-- A semisimple subalgebra has trivial centre. -/
theorem disjoint_centralizer : Disjoint 𝔩 𝔩.centralizer :=
  h𝔩.nondegenerate.mono_right h𝔩.centralizer_le_killingPerp

variable [CharZero K]

/-- An abelian ideal `V` of a semisimple subalgebra `𝔩` is zero. -/
theorem eq_bot_of_le_centralizer (hV : V.IsIdeal 𝔩) (abelian : V ≤ V.centralizer) : V = ⊥ := by
  -- The brackets with `V` span an ideal `N` of nilpotent elements.
  let N := ⁅V, 𝔩⁆
  have N_le : N ≤ V := le_transporter.1 (le_transporter_comm.1 hV.normalizes)
  have ideal : N.IsIdeal 𝔩 :=
    ⟨N_le.trans hV.le, fun b hb ↦ mem_transporter.2 fun y hy ↦ lie_mem_lie (N_le hy) hb⟩
  have nil : L.IsNilSubalgebra N :=
    { isSubalgebra := ideal.isSubalgebra
      isNilpotent x hx := isNilpotent_ad_of_mem_bracket hx (abelian (N_le hx)) }
  -- So `N` is orthogonal to `𝔩`, hence zero. Then `V` is central in `𝔩`, hence zero.
  have zero : N ≤ ⊥ := h𝔩.nondegenerate ideal.le
    (nil.le_killingPerp_normalizer.trans (killingPerp_antitone ideal.normalizes))
  exact bot_unique (h𝔩.disjoint_centralizer hV.le (le_transporter.2 zero))

/-- An ideal `V` of a semisimple subalgebra `𝔩` is semisimple, as its centre is an abelian ideal. -/
theorem of_isIdeal (hV : V.IsIdeal 𝔩) : L.IsSemisimpleSubalgebra V := by
  have normal : 𝔩 ≤ V.centralizer.normalizer :=
    hV.normalizes.trans normalizer_le_normalizer_centralizer
  have ideal : (V ⊓ V.centralizer).IsIdeal 𝔩 :=
    ⟨inf_le_left.trans hV.le, le_normalizer_inf hV.normalizes normal⟩
  have centerless : V ⊓ V.centralizer = ⊥ :=
    h𝔩.eq_bot_of_le_centralizer ideal (inf_le_right.trans (centralizer_antitone inf_le_left))
  exact hV.isSemisimpleSubalgebra (disjoint_iff.2 centerless) (h𝔩.nondegenerate.mono_left hV.le)

/-- The Killing form of a semisimple subalgebra, as a Lie algebra on its own, is nondegenerate. -/
theorem isKilling : LieAlgebra.IsKilling K h𝔩.ad_mem.toLieSubalgebra := by
  -- By Cartan's criterion it suffices that every abelian ideal `A` vanishes. Its image `V` in the
  -- ambient Lie algebra is an abelian ideal of `𝔩`.
  rw [← LieAlgebra.hasTrivialRadical_iff_isKilling,
    LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
  intro A abelian
  let V := A.toSubmodule.map 𝔩.subtype
  have ideal : V.IsIdeal 𝔩 := ⟨map_subtype_le .., fun a ha ↦
    Set.forall_mem_image.2 fun x hx ↦ ⟨_, A.lie_mem (x := ⟨a, ha⟩) hx, rfl⟩⟩
  have central : V ≤ V.centralizer := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact congr($(abelian.trivial ⟨x, hx⟩ ⟨y, hy⟩).1.1)
  have zero : V = ⊥ := h𝔩.eq_bot_of_le_centralizer ideal central
  exact A.eq_bot_iff.2 fun x hx ↦ Subtype.ext (zero.le ⟨x, hx, rfl⟩)

end IsSemisimpleSubalgebra

/-! ### The whole algebra -/

variable [CharZero K] (hL : L.IsKilling)
include hL

/-- The centre of a semisimple Lie algebra is trivial. -/
theorem IsKilling.eq_zero_of_forall_lie_eq_zero {ξ : Fin n → K}
    (central : ∀ ζ, ⁅ξ, ζ⁆ = 0) : ξ = 0 :=
  hL.ad_injective K <| ext_iff_mulVec.2 (by simpa using central)

/-- If its Killing form is nondegenerate, the whole Lie algebra is a semisimple subalgebra, as it
has no centre. -/
theorem IsKilling.isSemisimpleSubalgebra_top :
    L.IsSemisimpleSubalgebra (⊤ : Submodule K (Fin n → K)) :=
  isIdeal_top.isSemisimpleSubalgebra
    (centerless := disjoint_def.2 fun _ _ central ↦
      hL.eq_zero_of_forall_lie_eq_zero (central · trivial))
    (regular := disjoint_def.2 fun a _ perp ↦
      eq_of_forall_killing_eq (hL.isUnit_killing K) fun b ↦ by simp [mem_perp.1 perp b trivial])

end LieLattice

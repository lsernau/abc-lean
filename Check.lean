import Theorems.All
import Statements
import New.Extras.ArithmeticQuotients
import New.Extras.MumfordTate

/-!
# Types and axioms

For each theorem `X` of `src/Theorems`, this file proves the proposition `Statements.X` of
`Statements.lean` by that theorem, and checks that the proof uses only Lean's three standard axioms.
It also checks the axioms of the main theorems in `src/New/Extras`. The file fails to compile if a
type or a list of axioms differs. A proof that used `sorry` would show the axiom `sorryAx`.
-/

theorem Statements.abc.proof : Statements.abc := @Theorems.abc
/-- info: 'Statements.abc.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.abc.proof

theorem Statements.abc_explicit.proof : Statements.abc_explicit := @Theorems.abc_explicit
/-- info: 'Statements.abc_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.abc_explicit.proof

theorem Statements.abc_finite.proof : Statements.abc_finite := @Theorems.abc_finite
/-- info: 'Statements.abc_finite.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.abc_finite.proof

theorem Statements.abc_int.proof : Statements.abc_int := @Theorems.abc_int
/-- info: 'Statements.abc_int.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.abc_int.proof

theorem Statements.abc_numberField.proof : Statements.abc_numberField := @Theorems.abc_numberField
/-- info: 'Statements.abc_numberField.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.abc_numberField.proof

theorem Statements.abc_numberField_of_finrank_le.proof : Statements.abc_numberField_of_finrank_le :=
  @Theorems.abc_numberField_of_finrank_le
/-- info: 'Statements.abc_numberField_of_finrank_le.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.abc_numberField_of_finrank_le.proof

theorem Statements.abc_numberField_explicit.proof : Statements.abc_numberField_explicit :=
  @Theorems.abc_numberField_explicit
/-- info: 'Statements.abc_numberField_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.abc_numberField_explicit.proof

theorem Statements.abc_numberField_relative.proof : Statements.abc_numberField_relative :=
  @Theorems.abc_numberField_relative
/-- info: 'Statements.abc_numberField_relative.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.abc_numberField_relative.proof

theorem Statements.abc_numberField_all_degrees.proof : Statements.abc_numberField_all_degrees :=
  @Theorems.abc_numberField_all_degrees
/-- info: 'Statements.abc_numberField_all_degrees.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.abc_numberField_all_degrees.proof

theorem Statements.abc_numberField_all_degrees_two.proof : Statements.abc_numberField_all_degrees_two :=
  @Theorems.abc_numberField_all_degrees_two
/-- info: 'Statements.abc_numberField_all_degrees_two.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.abc_numberField_all_degrees_two.proof

theorem Statements.unit_equation_finite.proof : Statements.unit_equation_finite :=
  @Theorems.unit_equation_finite
/-- info: 'Statements.unit_equation_finite.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.unit_equation_finite.proof

theorem Statements.abc_many_terms.proof : Statements.abc_many_terms := @Theorems.abc_many_terms
/-- info: 'Statements.abc_many_terms.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.abc_many_terms.proof

theorem Statements.abc_many_terms_numberField.proof : Statements.abc_many_terms_numberField :=
  @Theorems.abc_many_terms_numberField
/-- info: 'Statements.abc_many_terms_numberField.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.abc_many_terms_numberField.proof

theorem Statements.abc_many_terms_explicit.proof : Statements.abc_many_terms_explicit :=
  @Theorems.abc_many_terms_explicit
/-- info: 'Statements.abc_many_terms_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.abc_many_terms_explicit.proof

theorem Statements.eventually_fermatLastTheoremFor.proof : Statements.eventually_fermatLastTheoremFor :=
  @Theorems.eventually_fermatLastTheoremFor
/-- info: 'Statements.eventually_fermatLastTheoremFor.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.eventually_fermatLastTheoremFor.proof

theorem Statements.fermatLastTheoremFor_of_lt.proof : Statements.fermatLastTheoremFor_of_lt :=
  @Theorems.fermatLastTheoremFor_of_lt
/-- info: 'Statements.fermatLastTheoremFor_of_lt.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.fermatLastTheoremFor_of_lt.proof

theorem Statements.fermat_catalan.proof : Statements.fermat_catalan := @Theorems.fermat_catalan
/-- info: 'Statements.fermat_catalan.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.fermat_catalan.proof

theorem Statements.generalized_fermat.proof : Statements.generalized_fermat :=
  @Theorems.generalized_fermat
/-- info: 'Statements.generalized_fermat.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.generalized_fermat.proof

theorem Statements.beal_finite.proof : Statements.beal_finite := @Theorems.beal_finite
/-- info: 'Statements.beal_finite.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.beal_finite.proof

theorem Statements.pillai.proof : Statements.pillai := @Theorems.pillai
/-- info: 'Statements.pillai.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.pillai.proof

theorem Statements.pillai_perfect_powers.proof : Statements.pillai_perfect_powers :=
  @Theorems.pillai_perfect_powers
/-- info: 'Statements.pillai_perfect_powers.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.pillai_perfect_powers.proof

theorem Statements.hall.proof : Statements.hall := @Theorems.hall
/-- info: 'Statements.hall.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.hall.proof

theorem Statements.mordell_equation_finite.proof : Statements.mordell_equation_finite :=
  @Theorems.mordell_equation_finite
/-- info: 'Statements.mordell_equation_finite.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mordell_equation_finite.proof

theorem Statements.mahler_waring.proof : Statements.mahler_waring := @Theorems.mahler_waring
/-- info: 'Statements.mahler_waring.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mahler_waring.proof

theorem Statements.infinite_non_wieferich.proof : Statements.infinite_non_wieferich :=
  @Theorems.infinite_non_wieferich
/-- info: 'Statements.infinite_non_wieferich.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.infinite_non_wieferich.proof

theorem Statements.powerful_triples_finite.proof : Statements.powerful_triples_finite :=
  @Theorems.powerful_triples_finite
/-- info: 'Statements.powerful_triples_finite.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.powerful_triples_finite.proof

theorem Statements.erdos_woods.proof : Statements.erdos_woods := @Theorems.erdos_woods
/-- info: 'Statements.erdos_woods.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.erdos_woods.proof

theorem Statements.erdos_woods_finite.proof : Statements.erdos_woods_finite :=
  @Theorems.erdos_woods_finite
/-- info: 'Statements.erdos_woods_finite.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.erdos_woods_finite.proof

theorem Statements.brocard_finite.proof : Statements.brocard_finite := @Theorems.brocard_finite
/-- info: 'Statements.brocard_finite.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.brocard_finite.proof

theorem Statements.fermat_surface_finite.proof : Statements.fermat_surface_finite :=
  @Theorems.fermat_surface_finite
/-- info: 'Statements.fermat_surface_finite.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.fermat_surface_finite.proof

theorem Statements.fermat_surface_effective.proof : Statements.fermat_surface_effective :=
  @Theorems.fermat_surface_effective
/-- info: 'Statements.fermat_surface_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.fermat_surface_effective.proof

theorem Statements.four_term_height_le.proof : Statements.four_term_height_le :=
  @Theorems.four_term_height_le
/-- info: 'Statements.four_term_height_le.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.four_term_height_le.proof

theorem Statements.erdos_szemeredi.proof : Statements.erdos_szemeredi := @Theorems.erdos_szemeredi
/-- info: 'Statements.erdos_szemeredi.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.erdos_szemeredi.proof

theorem Statements.erdos_szemeredi_iterated.proof : Statements.erdos_szemeredi_iterated :=
  @Theorems.erdos_szemeredi_iterated
/-- info: 'Statements.erdos_szemeredi_iterated.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.erdos_szemeredi_iterated.proof

theorem Statements.erdos_szemeredi_explicit.proof : Statements.erdos_szemeredi_explicit :=
  @Theorems.erdos_szemeredi_explicit
/-- info: 'Statements.erdos_szemeredi_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.erdos_szemeredi_explicit.proof

theorem Statements.erdos_szemeredi_three_sets.proof : Statements.erdos_szemeredi_three_sets :=
  @Theorems.erdos_szemeredi_three_sets
/-- info: 'Statements.erdos_szemeredi_three_sets.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.erdos_szemeredi_three_sets.proof

theorem Statements.szpiro.proof : Statements.szpiro := @Theorems.szpiro
/-- info: 'Statements.szpiro.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.szpiro.proof

theorem Statements.szpiro_explicit.proof : Statements.szpiro_explicit := @Theorems.szpiro_explicit
/-- info: 'Statements.szpiro_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.szpiro_explicit.proof

theorem Statements.szpiro_semistable.proof : Statements.szpiro_semistable :=
  @Theorems.szpiro_semistable
/-- info: 'Statements.szpiro_semistable.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.szpiro_semistable.proof

theorem Statements.szpiro_faltingsHeight.proof : Statements.szpiro_faltingsHeight :=
  @Theorems.szpiro_faltingsHeight
/-- info: 'Statements.szpiro_faltingsHeight.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.szpiro_faltingsHeight.proof

theorem Statements.szpiro_faltingsHeight_explicit.proof : Statements.szpiro_faltingsHeight_explicit :=
  @Theorems.szpiro_faltingsHeight_explicit
/-- info: 'Statements.szpiro_faltingsHeight_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.szpiro_faltingsHeight_explicit.proof

theorem Statements.szpiro_tamagawaProduct.proof : Statements.szpiro_tamagawaProduct :=
  @Theorems.szpiro_tamagawaProduct
/-- info: 'Statements.szpiro_tamagawaProduct.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.szpiro_tamagawaProduct.proof

theorem Statements.szpiro_tamagawaProduct_explicit.proof : Statements.szpiro_tamagawaProduct_explicit :=
  @Theorems.szpiro_tamagawaProduct_explicit
/-- info: 'Statements.szpiro_tamagawaProduct_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.szpiro_tamagawaProduct_explicit.proof

theorem Statements.exists_globallyMinimal.proof : Statements.exists_globallyMinimal :=
  @Theorems.exists_globallyMinimal
/-- info: 'Statements.exists_globallyMinimal.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_globallyMinimal.proof

theorem Statements.szpiro_numberField.proof : Statements.szpiro_numberField :=
  @Theorems.szpiro_numberField
/-- info: 'Statements.szpiro_numberField.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.szpiro_numberField.proof

theorem Statements.szpiro_numberField_explicit.proof : Statements.szpiro_numberField_explicit :=
  @Theorems.szpiro_numberField_explicit
/-- info: 'Statements.szpiro_numberField_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.szpiro_numberField_explicit.proof

theorem Statements.szpiro_height_j.proof : Statements.szpiro_height_j := @Theorems.szpiro_height_j
/-- info: 'Statements.szpiro_height_j.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.szpiro_height_j.proof

theorem Statements.riemannHypothesis.proof : Statements.riemannHypothesis :=
  @Theorems.riemannHypothesis
/-- info: 'Statements.riemannHypothesis.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.riemannHypothesis.proof

theorem Statements.generalizedRiemannHypothesis.proof : Statements.generalizedRiemannHypothesis :=
  @Theorems.generalizedRiemannHypothesis
/-- info: 'Statements.generalizedRiemannHypothesis.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.generalizedRiemannHypothesis.proof

theorem Statements.extendedRiemannHypothesis.proof : Statements.extendedRiemannHypothesis :=
  @Theorems.extendedRiemannHypothesis
/-- info: 'Statements.extendedRiemannHypothesis.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.extendedRiemannHypothesis.proof

theorem Statements.extendedRiemannHypothesis_entire.proof : Statements.extendedRiemannHypothesis_entire :=
  @Theorems.extendedRiemannHypothesis_entire
/-- info: 'Statements.extendedRiemannHypothesis_entire.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.extendedRiemannHypothesis_entire.proof

theorem Statements.exists_continuation_dedekindZeta.proof : Statements.exists_continuation_dedekindZeta :=
  @Theorems.exists_continuation_dedekindZeta
/-- info: 'Statements.exists_continuation_dedekindZeta.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_continuation_dedekindZeta.proof

theorem Statements.artin_holomorphy.proof : Statements.artin_holomorphy :=
  @Theorems.artin_holomorphy
/-- info: 'Statements.artin_holomorphy.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.artin_holomorphy.proof

theorem Statements.artin_holomorphy_riemannHypothesis.proof : Statements.artin_holomorphy_riemannHypothesis :=
  @Theorems.artin_holomorphy_riemannHypothesis
/-- info: 'Statements.artin_holomorphy_riemannHypothesis.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.artin_holomorphy_riemannHypothesis.proof

theorem Statements.exists_isArtinEulerFactor.proof : Statements.exists_isArtinEulerFactor :=
  @Theorems.exists_isArtinEulerFactor
/-- info: 'Statements.exists_isArtinEulerFactor.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_isArtinEulerFactor.proof

theorem Statements.dedekind_conjecture.proof : Statements.dedekind_conjecture :=
  @Theorems.dedekind_conjecture
/-- info: 'Statements.dedekind_conjecture.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.dedekind_conjecture.proof

theorem Statements.brauer_conjecture.proof : Statements.brauer_conjecture :=
  @Theorems.brauer_conjecture
/-- info: 'Statements.brauer_conjecture.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.brauer_conjecture.proof

theorem Statements.classGroup_torsion_le.proof : Statements.classGroup_torsion_le :=
  @Theorems.classGroup_torsion_le
/-- info: 'Statements.classGroup_torsion_le.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.classGroup_torsion_le.proof

theorem Statements.classGroup_torsion_le_explicit.proof : Statements.classGroup_torsion_le_explicit :=
  @Theorems.classGroup_torsion_le_explicit
/-- info: 'Statements.classGroup_torsion_le_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.classGroup_torsion_le_explicit.proof

theorem Statements.card_numberFields_discr_le.proof : Statements.card_numberFields_discr_le :=
  @Theorems.card_numberFields_discr_le
/-- info: 'Statements.card_numberFields_discr_le.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.card_numberFields_discr_le.proof

theorem Statements.card_numberFields_discr_le_explicit.proof : Statements.card_numberFields_discr_le_explicit :=
  @Theorems.card_numberFields_discr_le_explicit
/-- info: 'Statements.card_numberFields_discr_le_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.card_numberFields_discr_le_explicit.proof

theorem Statements.malle_upper_bound.proof : Statements.malle_upper_bound :=
  @Theorems.malle_upper_bound
/-- info: 'Statements.malle_upper_bound.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.malle_upper_bound.proof

theorem Statements.malle_upper_bound_explicit.proof : Statements.malle_upper_bound_explicit :=
  @Theorems.malle_upper_bound_explicit
/-- info: 'Statements.malle_upper_bound_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.malle_upper_bound_explicit.proof

theorem Statements.card_numberFields_discr_eq.proof : Statements.card_numberFields_discr_eq :=
  @Theorems.card_numberFields_discr_eq
/-- info: 'Statements.card_numberFields_discr_eq.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.card_numberFields_discr_eq.proof

theorem Statements.card_numberFields_discr_eq_explicit.proof : Statements.card_numberFields_discr_eq_explicit :=
  @Theorems.card_numberFields_discr_eq_explicit
/-- info: 'Statements.card_numberFields_discr_eq_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.card_numberFields_discr_eq_explicit.proof

theorem Statements.card_numberFields_unramified_outside.proof : Statements.card_numberFields_unramified_outside :=
  @Theorems.card_numberFields_unramified_outside
/-- info: 'Statements.card_numberFields_unramified_outside.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.card_numberFields_unramified_outside.proof

theorem Statements.card_numberFields_unramified_outside_explicit.proof : Statements.card_numberFields_unramified_outside_explicit :=
  @Theorems.card_numberFields_unramified_outside_explicit
/-- info: 'Statements.card_numberFields_unramified_outside_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.card_numberFields_unramified_outside_explicit.proof

theorem Statements.roth.proof : Statements.roth := @Theorems.roth
/-- info: 'Statements.roth.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.roth.proof

theorem Statements.roth_lower_bound.proof : Statements.roth_lower_bound :=
  @Theorems.roth_lower_bound
/-- info: 'Statements.roth_lower_bound.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.roth_lower_bound.proof

theorem Statements.not_liouvilleWith_of_isAlgebraic.proof : Statements.not_liouvilleWith_of_isAlgebraic :=
  @Theorems.not_liouvilleWith_of_isAlgebraic
/-- info: 'Statements.not_liouvilleWith_of_isAlgebraic.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.not_liouvilleWith_of_isAlgebraic.proof

theorem Statements.roth_effective.proof : Statements.roth_effective := @Theorems.roth_effective
/-- info: 'Statements.roth_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.roth_effective.proof

theorem Statements.ridout.proof : Statements.ridout := @Theorems.ridout
/-- info: 'Statements.ridout.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.ridout.proof

theorem Statements.ridout_effective.proof : Statements.ridout_effective :=
  @Theorems.ridout_effective
/-- info: 'Statements.ridout_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.ridout_effective.proof

theorem Statements.thue.proof : Statements.thue := @Theorems.thue
/-- info: 'Statements.thue.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.thue.proof

theorem Statements.schmidt_subspace.proof : Statements.schmidt_subspace :=
  @Theorems.schmidt_subspace
/-- info: 'Statements.schmidt_subspace.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.schmidt_subspace.proof

theorem Statements.schmidt_subspace_numberField.proof : Statements.schmidt_subspace_numberField :=
  @Theorems.schmidt_subspace_numberField
/-- info: 'Statements.schmidt_subspace_numberField.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.schmidt_subspace_numberField.proof

theorem Statements.schmidt_subspace_effective.proof : Statements.schmidt_subspace_effective :=
  @Theorems.schmidt_subspace_effective
/-- info: 'Statements.schmidt_subspace_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.schmidt_subspace_effective.proof

theorem Statements.skolem_decidable.proof : Statements.skolem_decidable :=
  @Theorems.skolem_decidable
/-- info: 'Statements.skolem_decidable.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.skolem_decidable.proof

theorem Statements.skolem_explicit.proof : Statements.skolem_explicit := @Theorems.skolem_explicit
/-- info: 'Statements.skolem_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.skolem_explicit.proof

theorem Statements.skolem_mahler_lech.proof : Statements.skolem_mahler_lech :=
  @Theorems.skolem_mahler_lech
/-- info: 'Statements.skolem_mahler_lech.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.skolem_mahler_lech.proof

theorem Statements.skolem_mahler_lech_explicit.proof : Statements.skolem_mahler_lech_explicit :=
  @Theorems.skolem_mahler_lech_explicit
/-- info: 'Statements.skolem_mahler_lech_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.skolem_mahler_lech_explicit.proof

theorem Statements.skolem_mahler_lech_computable.proof : Statements.skolem_mahler_lech_computable :=
  @Theorems.skolem_mahler_lech_computable
/-- info: 'Statements.skolem_mahler_lech_computable.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.skolem_mahler_lech_computable.proof

theorem Statements.positivity_decidable_of_separable.proof : Statements.positivity_decidable_of_separable :=
  @Theorems.positivity_decidable_of_separable
/-- info: 'Statements.positivity_decidable_of_separable.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.positivity_decidable_of_separable.proof

theorem Statements.positivity_explicit_of_separable.proof : Statements.positivity_explicit_of_separable :=
  @Theorems.positivity_explicit_of_separable
/-- info: 'Statements.positivity_explicit_of_separable.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.positivity_explicit_of_separable.proof

theorem Statements.ultimate_positivity_decidable_of_separable.proof : Statements.ultimate_positivity_decidable_of_separable :=
  @Theorems.ultimate_positivity_decidable_of_separable
/-- info: 'Statements.ultimate_positivity_decidable_of_separable.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.ultimate_positivity_decidable_of_separable.proof

theorem Statements.ultimate_positivity_explicit_of_separable.proof : Statements.ultimate_positivity_explicit_of_separable :=
  @Theorems.ultimate_positivity_explicit_of_separable
/-- info: 'Statements.ultimate_positivity_explicit_of_separable.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.ultimate_positivity_explicit_of_separable.proof

theorem Statements.positivity_decidable_of_order_le_five.proof : Statements.positivity_decidable_of_order_le_five :=
  @Theorems.positivity_decidable_of_order_le_five
/-- info: 'Statements.positivity_decidable_of_order_le_five.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.positivity_decidable_of_order_le_five.proof

theorem Statements.positivity_decidable_of_hasTameClasses.proof : Statements.positivity_decidable_of_hasTameClasses :=
  @Theorems.positivity_decidable_of_hasTameClasses
/-- info: 'Statements.positivity_decidable_of_hasTameClasses.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.positivity_decidable_of_hasTameClasses.proof

theorem Statements.positivity_explicit_of_hasTameClasses.proof : Statements.positivity_explicit_of_hasTameClasses :=
  @Theorems.positivity_explicit_of_hasTameClasses
/-- info: 'Statements.positivity_explicit_of_hasTameClasses.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.positivity_explicit_of_hasTameClasses.proof

theorem Statements.positivity_decidable_of_simple_dominant.proof : Statements.positivity_decidable_of_simple_dominant :=
  @Theorems.positivity_decidable_of_simple_dominant
/-- info: 'Statements.positivity_decidable_of_simple_dominant.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.positivity_decidable_of_simple_dominant.proof

theorem Statements.sign_eq_sign_dominantPart.proof : Statements.sign_eq_sign_dominantPart :=
  @Theorems.sign_eq_sign_dominantPart
/-- info: 'Statements.sign_eq_sign_dominantPart.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.sign_eq_sign_dominantPart.proof

theorem Statements.sign_dichotomy_of_isTameClass.proof : Statements.sign_dichotomy_of_isTameClass :=
  @Theorems.sign_dichotomy_of_isTameClass
/-- info: 'Statements.sign_dichotomy_of_isTameClass.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.sign_dichotomy_of_isTameClass.proof

theorem Statements.exists_classForm.proof : Statements.exists_classForm :=
  @Theorems.exists_classForm
/-- info: 'Statements.exists_classForm.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_classForm.proof

theorem Statements.classForm_isNondegenerate.proof : Statements.classForm_isNondegenerate :=
  @Theorems.classForm_isNondegenerate
/-- info: 'Statements.classForm_isNondegenerate.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.classForm_isNondegenerate.proof

theorem Statements.classForm_sum_natDegree_le.proof : Statements.classForm_sum_natDegree_le :=
  @Theorems.classForm_sum_natDegree_le
/-- info: 'Statements.classForm_sum_natDegree_le.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.classForm_sum_natDegree_le.proof

theorem Statements.classForm_dominantDegree_eq_zero.proof : Statements.classForm_dominantDegree_eq_zero :=
  @Theorems.classForm_dominantDegree_eq_zero
/-- info: 'Statements.classForm_dominantDegree_eq_zero.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.classForm_dominantDegree_eq_zero.proof

theorem Statements.isTameClass_of_dominantDegree_eq_zero.proof : Statements.isTameClass_of_dominantDegree_eq_zero :=
  @Theorems.isTameClass_of_dominantDegree_eq_zero
/-- info: 'Statements.isTameClass_of_dominantDegree_eq_zero.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.isTameClass_of_dominantDegree_eq_zero.proof

theorem Statements.fueter_polya_conjecture.proof : Statements.fueter_polya_conjecture :=
  @Theorems.fueter_polya_conjecture
/-- info: 'Statements.fueter_polya_conjecture.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.fueter_polya_conjecture.proof

theorem Statements.bijOn_cantor_pairing.proof : Statements.bijOn_cantor_pairing :=
  @Theorems.bijOn_cantor_pairing
/-- info: 'Statements.bijOn_cantor_pairing.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.bijOn_cantor_pairing.proof

theorem Statements.totalDegree_eq_two_of_bijOn_sector.proof : Statements.totalDegree_eq_two_of_bijOn_sector :=
  @Theorems.totalDegree_eq_two_of_bijOn_sector
/-- info: 'Statements.totalDegree_eq_two_of_bijOn_sector.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.totalDegree_eq_two_of_bijOn_sector.proof

theorem Statements.not_irrational_of_bijOn_sector.proof : Statements.not_irrational_of_bijOn_sector :=
  @Theorems.not_irrational_of_bijOn_sector
/-- info: 'Statements.not_irrational_of_bijOn_sector.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.not_irrational_of_bijOn_sector.proof

theorem Statements.range_eval_int_ne_range_nat.proof : Statements.range_eval_int_ne_range_nat :=
  @Theorems.range_eval_int_ne_range_nat
/-- info: 'Statements.range_eval_int_ne_range_nat.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.range_eval_int_ne_range_nat.proof

theorem Statements.encard_range_eval_int_le_of_bddBelow.proof : Statements.encard_range_eval_int_le_of_bddBelow :=
  @Theorems.encard_range_eval_int_le_of_bddBelow
/-- info: 'Statements.encard_range_eval_int_le_of_bddBelow.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.encard_range_eval_int_le_of_bddBelow.proof

theorem Statements.not_bijOn_eval_int.proof : Statements.not_bijOn_eval_int :=
  @Theorems.not_bijOn_eval_int
/-- info: 'Statements.not_bijOn_eval_int.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.not_bijOn_eval_int.proof

theorem Statements.not_bijective_eval_rat.proof : Statements.not_bijective_eval_rat :=
  @Theorems.not_bijective_eval_rat
/-- info: 'Statements.not_bijective_eval_rat.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.not_bijective_eval_rat.proof

theorem Statements.exists_injective_eval_rat.proof : Statements.exists_injective_eval_rat :=
  @Theorems.exists_injective_eval_rat
/-- info: 'Statements.exists_injective_eval_rat.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_injective_eval_rat.proof

theorem Statements.injective_pow_add_three_mul_pow.proof : Statements.injective_pow_add_three_mul_pow :=
  @Theorems.injective_pow_add_three_mul_pow
/-- info: 'Statements.injective_pow_add_three_mul_pow.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.injective_pow_add_three_mul_pow.proof

theorem Statements.mordell.proof : Statements.mordell := @Theorems.mordell
/-- info: 'Statements.mordell.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mordell.proof

theorem Statements.mordell_uniform.proof : Statements.mordell_uniform := @Theorems.mordell_uniform
/-- info: 'Statements.mordell_uniform.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mordell_uniform.proof

theorem Statements.mordell_uniform_explicit.proof : Statements.mordell_uniform_explicit :=
  @Theorems.mordell_uniform_explicit
/-- info: 'Statements.mordell_uniform_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mordell_uniform_explicit.proof

theorem Statements.mordell_uniform_strong.proof : Statements.mordell_uniform_strong :=
  @Theorems.mordell_uniform_strong
/-- info: 'Statements.mordell_uniform_strong.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mordell_uniform_strong.proof

theorem Statements.mordell_uniform_strong_effective.proof : Statements.mordell_uniform_strong_effective :=
  @Theorems.mordell_uniform_strong_effective
/-- info: 'Statements.mordell_uniform_strong_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mordell_uniform_strong_effective.proof

theorem Statements.mordell_affine_plane_curve.proof : Statements.mordell_affine_plane_curve :=
  @Theorems.mordell_affine_plane_curve
/-- info: 'Statements.mordell_affine_plane_curve.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mordell_affine_plane_curve.proof

theorem Statements.mordell_effective.proof : Statements.mordell_effective :=
  @Theorems.mordell_effective
/-- info: 'Statements.mordell_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mordell_effective.proof

theorem Statements.mordell_plane_curve.proof : Statements.mordell_plane_curve :=
  @Theorems.mordell_plane_curve
/-- info: 'Statements.mordell_plane_curve.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mordell_plane_curve.proof

theorem Statements.mordell_plane_curve_effective.proof : Statements.mordell_plane_curve_effective :=
  @Theorems.mordell_plane_curve_effective
/-- info: 'Statements.mordell_plane_curve_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mordell_plane_curve_effective.proof

theorem Statements.mordell_superelliptic.proof : Statements.mordell_superelliptic :=
  @Theorems.mordell_superelliptic
/-- info: 'Statements.mordell_superelliptic.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mordell_superelliptic.proof

theorem Statements.mordell_superelliptic_effective.proof : Statements.mordell_superelliptic_effective :=
  @Theorems.mordell_superelliptic_effective
/-- info: 'Statements.mordell_superelliptic_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mordell_superelliptic_effective.proof

theorem Statements.mordell_hyperelliptic.proof : Statements.mordell_hyperelliptic :=
  @Theorems.mordell_hyperelliptic
/-- info: 'Statements.mordell_hyperelliptic.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mordell_hyperelliptic.proof

theorem Statements.fermat_curve_finite.proof : Statements.fermat_curve_finite :=
  @Theorems.fermat_curve_finite
/-- info: 'Statements.fermat_curve_finite.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.fermat_curve_finite.proof

theorem Statements.sharp_mordell.proof : Statements.sharp_mordell := @Theorems.sharp_mordell
/-- info: 'Statements.sharp_mordell.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.sharp_mordell.proof

theorem Statements.sharp_mordell_families.proof : Statements.sharp_mordell_families :=
  @Theorems.sharp_mordell_families
/-- info: 'Statements.sharp_mordell_families.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.sharp_mordell_families.proof

theorem Statements.sharp_mordell_explicit_family.proof : Statements.sharp_mordell_explicit_family :=
  @Theorems.sharp_mordell_explicit_family
/-- info: 'Statements.sharp_mordell_explicit_family.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.sharp_mordell_explicit_family.proof

theorem Statements.sharp_mordell_explicit.proof : Statements.sharp_mordell_explicit :=
  @Theorems.sharp_mordell_explicit
/-- info: 'Statements.sharp_mordell_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.sharp_mordell_explicit.proof

theorem Statements.sharp_mordell_discs.proof : Statements.sharp_mordell_discs :=
  @Theorems.sharp_mordell_discs
/-- info: 'Statements.sharp_mordell_discs.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.sharp_mordell_discs.proof

theorem Statements.sharp_mordell_pluricanonical.proof : Statements.sharp_mordell_pluricanonical :=
  @Theorems.sharp_mordell_pluricanonical
/-- info: 'Statements.sharp_mordell_pluricanonical.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.sharp_mordell_pluricanonical.proof

theorem Statements.discHeight_sub_weilHeight_bounded.proof : Statements.discHeight_sub_weilHeight_bounded :=
  @Theorems.discHeight_sub_weilHeight_bounded
/-- info: 'Statements.discHeight_sub_weilHeight_bounded.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.discHeight_sub_weilHeight_bounded.proof

theorem Statements.isGLB_discHeight.proof : Statements.isGLB_discHeight :=
  @Theorems.isGLB_discHeight
/-- info: 'Statements.isGLB_discHeight.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.isGLB_discHeight.proof

theorem Statements.exists_coordinate_and_expansion.proof : Statements.exists_coordinate_and_expansion :=
  @Theorems.exists_coordinate_and_expansion
/-- info: 'Statements.exists_coordinate_and_expansion.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_coordinate_and_expansion.proof

theorem Statements.exists_rational_points_above_divisor.proof : Statements.exists_rational_points_above_divisor :=
  @Theorems.exists_rational_points_above_divisor
/-- info: 'Statements.exists_rational_points_above_divisor.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_rational_points_above_divisor.proof

theorem Statements.finite_bad_primes.proof : Statements.finite_bad_primes :=
  @Theorems.finite_bad_primes
/-- info: 'Statements.finite_bad_primes.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.finite_bad_primes.proof

theorem Statements.isGoodAt_iff_hasGoodReduction.proof : Statements.isGoodAt_iff_hasGoodReduction :=
  @Theorems.isGoodAt_iff_hasGoodReduction
/-- info: 'Statements.isGoodAt_iff_hasGoodReduction.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.isGoodAt_iff_hasGoodReduction.proof

theorem Statements.siegel.proof : Statements.siegel := @Theorems.siegel
/-- info: 'Statements.siegel.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.siegel.proof

theorem Statements.siegel_effective.proof : Statements.siegel_effective :=
  @Theorems.siegel_effective
/-- info: 'Statements.siegel_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.siegel_effective.proof

theorem Statements.siegel_hyperelliptic.proof : Statements.siegel_hyperelliptic :=
  @Theorems.siegel_hyperelliptic
/-- info: 'Statements.siegel_hyperelliptic.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.siegel_hyperelliptic.proof

theorem Statements.siegel_elliptic.proof : Statements.siegel_elliptic := @Theorems.siegel_elliptic
/-- info: 'Statements.siegel_elliptic.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.siegel_elliptic.proof

theorem Statements.siegel_elliptic_int.proof : Statements.siegel_elliptic_int :=
  @Theorems.siegel_elliptic_int
/-- info: 'Statements.siegel_elliptic_int.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.siegel_elliptic_int.proof

theorem Statements.shafarevich.proof : Statements.shafarevich := @Theorems.shafarevich
/-- info: 'Statements.shafarevich.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.shafarevich.proof

theorem Statements.shafarevich_effective.proof : Statements.shafarevich_effective :=
  @Theorems.shafarevich_effective
/-- info: 'Statements.shafarevich_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.shafarevich_effective.proof

theorem Statements.shafarevich_elliptic.proof : Statements.shafarevich_elliptic :=
  @Theorems.shafarevich_elliptic
/-- info: 'Statements.shafarevich_elliptic.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.shafarevich_elliptic.proof

theorem Statements.bogomolov_miyaoka_yau.proof : Statements.bogomolov_miyaoka_yau :=
  @Theorems.bogomolov_miyaoka_yau
/-- info: 'Statements.bogomolov_miyaoka_yau.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.bogomolov_miyaoka_yau.proof

theorem Statements.canonical_class_inequality.proof : Statements.canonical_class_inequality :=
  @Theorems.canonical_class_inequality
/-- info: 'Statements.canonical_class_inequality.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.canonical_class_inequality.proof

theorem Statements.bogomolov_miyaoka_yau_explicit.proof : Statements.bogomolov_miyaoka_yau_explicit :=
  @Theorems.bogomolov_miyaoka_yau_explicit
/-- info: 'Statements.bogomolov_miyaoka_yau_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.bogomolov_miyaoka_yau_explicit.proof

theorem Statements.szpiro_higher_genus.proof : Statements.szpiro_higher_genus :=
  @Theorems.szpiro_higher_genus
/-- info: 'Statements.szpiro_higher_genus.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.szpiro_higher_genus.proof

theorem Statements.szpiro_higher_genus_explicit.proof : Statements.szpiro_higher_genus_explicit :=
  @Theorems.szpiro_higher_genus_explicit
/-- info: 'Statements.szpiro_higher_genus_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.szpiro_higher_genus_explicit.proof

theorem Statements.vojta.proof : Statements.vojta := @Theorems.vojta
/-- info: 'Statements.vojta.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.vojta.proof

theorem Statements.vojta_truncated.proof : Statements.vojta_truncated := @Theorems.vojta_truncated
/-- info: 'Statements.vojta_truncated.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.vojta_truncated.proof

theorem Statements.vojta_all_degrees.proof : Statements.vojta_all_degrees :=
  @Theorems.vojta_all_degrees
/-- info: 'Statements.vojta_all_degrees.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.vojta_all_degrees.proof

theorem Statements.vojta_explicit.proof : Statements.vojta_explicit := @Theorems.vojta_explicit
/-- info: 'Statements.vojta_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.vojta_explicit.proof

theorem Statements.bombieri_lang.proof : Statements.bombieri_lang := @Theorems.bombieri_lang
/-- info: 'Statements.bombieri_lang.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.bombieri_lang.proof

theorem Statements.bombieri_lang_strong.proof : Statements.bombieri_lang_strong :=
  @Theorems.bombieri_lang_strong
/-- info: 'Statements.bombieri_lang_strong.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.bombieri_lang_strong.proof

theorem Statements.bombieri_lang_effective.proof : Statements.bombieri_lang_effective :=
  @Theorems.bombieri_lang_effective
/-- info: 'Statements.bombieri_lang_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.bombieri_lang_effective.proof

theorem Statements.bombieri_lang_explicit.proof : Statements.bombieri_lang_explicit :=
  @Theorems.bombieri_lang_explicit
/-- info: 'Statements.bombieri_lang_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.bombieri_lang_explicit.proof

theorem Statements.exists_chart_size.proof : Statements.exists_chart_size :=
  @Theorems.exists_chart_size
/-- info: 'Statements.exists_chart_size.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_chart_size.proof

theorem Statements.bombieri_lang_uniform.proof : Statements.bombieri_lang_uniform :=
  @Theorems.bombieri_lang_uniform
/-- info: 'Statements.bombieri_lang_uniform.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.bombieri_lang_uniform.proof

theorem Statements.bombieri_lang_uniform_explicit.proof : Statements.bombieri_lang_uniform_explicit :=
  @Theorems.bombieri_lang_uniform_explicit
/-- info: 'Statements.bombieri_lang_uniform_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.bombieri_lang_uniform_explicit.proof

theorem Statements.bombieri_lang_uniform_cover.proof : Statements.bombieri_lang_uniform_cover :=
  @Theorems.bombieri_lang_uniform_cover
/-- info: 'Statements.bombieri_lang_uniform_cover.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.bombieri_lang_uniform_cover.proof

theorem Statements.bombieri_lang_uniform_count.proof : Statements.bombieri_lang_uniform_count :=
  @Theorems.bombieri_lang_uniform_count
/-- info: 'Statements.bombieri_lang_uniform_count.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.bombieri_lang_uniform_count.proof

theorem Statements.lang_vojta.proof : Statements.lang_vojta := @Theorems.lang_vojta
/-- info: 'Statements.lang_vojta.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.lang_vojta.proof

theorem Statements.lang_vojta_strong.proof : Statements.lang_vojta_strong :=
  @Theorems.lang_vojta_strong
/-- info: 'Statements.lang_vojta_strong.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.lang_vojta_strong.proof

theorem Statements.lang_vojta_effective.proof : Statements.lang_vojta_effective :=
  @Theorems.lang_vojta_effective
/-- info: 'Statements.lang_vojta_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.lang_vojta_effective.proof

theorem Statements.lang_vojta_special_set.proof : Statements.lang_vojta_special_set :=
  @Theorems.lang_vojta_special_set
/-- info: 'Statements.lang_vojta_special_set.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.lang_vojta_special_set.proof

theorem Statements.lang_special_set.proof : Statements.lang_special_set :=
  @Theorems.lang_special_set
/-- info: 'Statements.lang_special_set.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.lang_special_set.proof

theorem Statements.kobayashi_lang.proof : Statements.kobayashi_lang := @Theorems.kobayashi_lang
/-- info: 'Statements.kobayashi_lang.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.kobayashi_lang.proof

theorem Statements.kobayashi_lang_logarithmic.proof : Statements.kobayashi_lang_logarithmic :=
  @Theorems.kobayashi_lang_logarithmic
/-- info: 'Statements.kobayashi_lang_logarithmic.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.kobayashi_lang_logarithmic.proof

theorem Statements.lang_hyperbolic.proof : Statements.lang_hyperbolic := @Theorems.lang_hyperbolic
/-- info: 'Statements.lang_hyperbolic.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.lang_hyperbolic.proof

theorem Statements.lang_hyperbolic_effective.proof : Statements.lang_hyperbolic_effective :=
  @Theorems.lang_hyperbolic_effective
/-- info: 'Statements.lang_hyperbolic_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.lang_hyperbolic_effective.proof

theorem Statements.lang_vojta_hyperbolic_effective.proof : Statements.lang_vojta_hyperbolic_effective :=
  @Theorems.lang_vojta_hyperbolic_effective
/-- info: 'Statements.lang_vojta_hyperbolic_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.lang_vojta_hyperbolic_effective.proof

theorem Statements.lang_hyperbolic_computable.proof : Statements.lang_hyperbolic_computable :=
  @Theorems.lang_hyperbolic_computable
/-- info: 'Statements.lang_hyperbolic_computable.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.lang_hyperbolic_computable.proof

theorem Statements.shafarevich_hypersurfaces.proof : Statements.shafarevich_hypersurfaces :=
  @Theorems.shafarevich_hypersurfaces
/-- info: 'Statements.shafarevich_hypersurfaces.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.shafarevich_hypersurfaces.proof

theorem Statements.shafarevich_hypersurfaces_count.proof : Statements.shafarevich_hypersurfaces_count :=
  @Theorems.shafarevich_hypersurfaces_count
/-- info: 'Statements.shafarevich_hypersurfaces_count.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.shafarevich_hypersurfaces_count.proof

theorem Statements.shafarevich_hypersurfaces_effective.proof : Statements.shafarevich_hypersurfaces_effective :=
  @Theorems.shafarevich_hypersurfaces_effective
/-- info: 'Statements.shafarevich_hypersurfaces_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.shafarevich_hypersurfaces_effective.proof

theorem Statements.shafarevich_generalType.proof : Statements.shafarevich_generalType :=
  @Theorems.shafarevich_generalType
/-- info: 'Statements.shafarevich_generalType.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.shafarevich_generalType.proof

theorem Statements.shafarevich_generalType_count.proof : Statements.shafarevich_generalType_count :=
  @Theorems.shafarevich_generalType_count
/-- info: 'Statements.shafarevich_generalType_count.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.shafarevich_generalType_count.proof

theorem Statements.shafarevich_generalType_effective.proof : Statements.shafarevich_generalType_effective :=
  @Theorems.shafarevich_generalType_effective
/-- info: 'Statements.shafarevich_generalType_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.shafarevich_generalType_effective.proof

theorem Statements.shafarevich_canonicallyPolarised.proof : Statements.shafarevich_canonicallyPolarised :=
  @Theorems.shafarevich_canonicallyPolarised
/-- info: 'Statements.shafarevich_canonicallyPolarised.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.shafarevich_canonicallyPolarised.proof

theorem Statements.shafarevich_canonicallyPolarised_count.proof : Statements.shafarevich_canonicallyPolarised_count :=
  @Theorems.shafarevich_canonicallyPolarised_count
/-- info: 'Statements.shafarevich_canonicallyPolarised_count.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.shafarevich_canonicallyPolarised_count.proof

theorem Statements.shafarevich_minimalSurfaces.proof : Statements.shafarevich_minimalSurfaces :=
  @Theorems.shafarevich_minimalSurfaces
/-- info: 'Statements.shafarevich_minimalSurfaces.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.shafarevich_minimalSurfaces.proof

theorem Statements.shafarevich_minimalSurfaces_count.proof : Statements.shafarevich_minimalSurfaces_count :=
  @Theorems.shafarevich_minimalSurfaces_count
/-- info: 'Statements.shafarevich_minimalSurfaces_count.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.shafarevich_minimalSurfaces_count.proof

theorem Statements.faltings.proof : Statements.faltings := @Theorems.faltings
/-- info: 'Statements.faltings.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.faltings.proof

theorem Statements.faltings_finite.proof : Statements.faltings_finite := @Theorems.faltings_finite
/-- info: 'Statements.faltings_finite.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.faltings_finite.proof

theorem Statements.mordell_lang.proof : Statements.mordell_lang := @Theorems.mordell_lang
/-- info: 'Statements.mordell_lang.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mordell_lang.proof

theorem Statements.faltings_effective.proof : Statements.faltings_effective :=
  @Theorems.faltings_effective
/-- info: 'Statements.faltings_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.faltings_effective.proof

theorem Statements.faltings_effective_degree.proof : Statements.faltings_effective_degree :=
  @Theorems.faltings_effective_degree
/-- info: 'Statements.faltings_effective_degree.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.faltings_effective_degree.proof

theorem Statements.exists_closedEmbedding.proof : Statements.exists_closedEmbedding :=
  @Theorems.exists_closedEmbedding
/-- info: 'Statements.exists_closedEmbedding.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_closedEmbedding.proof

theorem Statements.exists_equations_and_subtraction_laws.proof : Statements.exists_equations_and_subtraction_laws :=
  @Theorems.exists_equations_and_subtraction_laws
/-- info: 'Statements.exists_equations_and_subtraction_laws.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_equations_and_subtraction_laws.proof

theorem Statements.exists_hasCoordinates_of_rational.proof : Statements.exists_hasCoordinates_of_rational :=
  @Theorems.exists_hasCoordinates_of_rational
/-- info: 'Statements.exists_hasCoordinates_of_rational.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_hasCoordinates_of_rational.proof

theorem Statements.exists_groupWithLogForms_abelianVariety.proof : Statements.exists_groupWithLogForms_abelianVariety :=
  @Theorems.exists_groupWithLogForms_abelianVariety
/-- info: 'Statements.exists_groupWithLogForms_abelianVariety.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_groupWithLogForms_abelianVariety.proof

theorem Statements.faltings_logForms.proof : Statements.faltings_logForms :=
  @Theorems.faltings_logForms
/-- info: 'Statements.faltings_logForms.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.faltings_logForms.proof

theorem Statements.faltings_logForms_effective.proof : Statements.faltings_logForms_effective :=
  @Theorems.faltings_logForms_effective
/-- info: 'Statements.faltings_logForms_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.faltings_logForms_effective.proof

theorem Statements.faltings_logForms_cosets.proof : Statements.faltings_logForms_cosets :=
  @Theorems.faltings_logForms_cosets
/-- info: 'Statements.faltings_logForms_cosets.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.faltings_logForms_cosets.proof

theorem Statements.exists_groupWithLogForms_multiplicative.proof : Statements.exists_groupWithLogForms_multiplicative :=
  @Theorems.exists_groupWithLogForms_multiplicative
/-- info: 'Statements.exists_groupWithLogForms_multiplicative.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_groupWithLogForms_multiplicative.proof

theorem Statements.torsion_conjecture.proof : Statements.torsion_conjecture :=
  @Theorems.torsion_conjecture
/-- info: 'Statements.torsion_conjecture.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.torsion_conjecture.proof

theorem Statements.torsion_conjecture_explicit.proof : Statements.torsion_conjecture_explicit :=
  @Theorems.torsion_conjecture_explicit
/-- info: 'Statements.torsion_conjecture_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.torsion_conjecture_explicit.proof

theorem Statements.torsion_conjecture_cm.proof : Statements.torsion_conjecture_cm :=
  @Theorems.torsion_conjecture_cm
/-- info: 'Statements.torsion_conjecture_cm.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.torsion_conjecture_cm.proof

theorem Statements.mem_cmNumbers_of_isOfFinOrder.proof : Statements.mem_cmNumbers_of_isOfFinOrder :=
  @Theorems.mem_cmNumbers_of_isOfFinOrder
/-- info: 'Statements.mem_cmNumbers_of_isOfFinOrder.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mem_cmNumbers_of_isOfFinOrder.proof

theorem Statements.mem_cmNumbers_of_isTotallyReal_or_isCMField.proof : Statements.mem_cmNumbers_of_isTotallyReal_or_isCMField :=
  @Theorems.mem_cmNumbers_of_isTotallyReal_or_isCMField
/-- info: 'Statements.mem_cmNumbers_of_isTotallyReal_or_isCMField.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mem_cmNumbers_of_isTotallyReal_or_isCMField.proof

theorem Statements.serre_uniformity.proof : Statements.serre_uniformity :=
  @Theorems.serre_uniformity
/-- info: 'Statements.serre_uniformity.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.serre_uniformity.proof

theorem Statements.serre_uniformity_explicit.proof : Statements.serre_uniformity_explicit :=
  @Theorems.serre_uniformity_explicit
/-- info: 'Statements.serre_uniformity_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.serre_uniformity_explicit.proof

theorem Statements.serre_uniformity_rat.proof : Statements.serre_uniformity_rat :=
  @Theorems.serre_uniformity_rat
/-- info: 'Statements.serre_uniformity_rat.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.serre_uniformity_rat.proof

theorem Statements.height_conjecture.proof : Statements.height_conjecture :=
  @Theorems.height_conjecture
/-- info: 'Statements.height_conjecture.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.height_conjecture.proof

theorem Statements.height_conjecture_semistable.proof : Statements.height_conjecture_semistable :=
  @Theorems.height_conjecture_semistable
/-- info: 'Statements.height_conjecture_semistable.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.height_conjecture_semistable.proof

theorem Statements.height_conjecture_explicit.proof : Statements.height_conjecture_explicit :=
  @Theorems.height_conjecture_explicit
/-- info: 'Statements.height_conjecture_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.height_conjecture_explicit.proof

theorem Statements.height_conjecture_sharp.proof : Statements.height_conjecture_sharp :=
  @Theorems.height_conjecture_sharp
/-- info: 'Statements.height_conjecture_sharp.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.height_conjecture_sharp.proof

theorem Statements.finite_setOf_not_hasGoodReductionAt.proof : Statements.finite_setOf_not_hasGoodReductionAt :=
  @Theorems.finite_setOf_not_hasGoodReductionAt
/-- info: 'Statements.finite_setOf_not_hasGoodReductionAt.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.finite_setOf_not_hasGoodReductionAt.proof

theorem Statements.exists_regular_topForm.proof : Statements.exists_regular_topForm :=
  @Theorems.exists_regular_topForm
/-- info: 'Statements.exists_regular_topForm.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_regular_topForm.proof

theorem Statements.exists_isFunctionFieldOver.proof : Statements.exists_isFunctionFieldOver :=
  @Theorems.exists_isFunctionFieldOver
/-- info: 'Statements.exists_isFunctionFieldOver.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_isFunctionFieldOver.proof

theorem Statements.faltingsHeightOver_eq_arakelovDegree.proof : Statements.faltingsHeightOver_eq_arakelovDegree :=
  @Theorems.faltingsHeightOver_eq_arakelovDegree
/-- info: 'Statements.faltingsHeightOver_eq_arakelovDegree.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.faltingsHeightOver_eq_arakelovDegree.proof

theorem Statements.faltingsHeightOver_eq_of_isNeron.proof : Statements.faltingsHeightOver_eq_of_isNeron :=
  @Theorems.faltingsHeightOver_eq_of_isNeron
/-- info: 'Statements.faltingsHeightOver_eq_of_isNeron.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.faltingsHeightOver_eq_of_isNeron.proof

theorem Statements.faltingsHeightOver_comp_le.proof : Statements.faltingsHeightOver_comp_le :=
  @Theorems.faltingsHeightOver_comp_le
/-- info: 'Statements.faltingsHeightOver_comp_le.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.faltingsHeightOver_comp_le.proof

theorem Statements.isGLB_stableFaltingsHeight.proof : Statements.isGLB_stableFaltingsHeight :=
  @Theorems.isGLB_stableFaltingsHeight
/-- info: 'Statements.isGLB_stableFaltingsHeight.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.isGLB_stableFaltingsHeight.proof

theorem Statements.faltingsHeightOver_eq_stableFaltingsHeight.proof : Statements.faltingsHeightOver_eq_stableFaltingsHeight :=
  @Theorems.faltingsHeightOver_eq_stableFaltingsHeight
/-- info: 'Statements.faltingsHeightOver_eq_stableFaltingsHeight.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.faltingsHeightOver_eq_stableFaltingsHeight.proof

theorem Statements.stableFaltingsHeight_eq_arakelovDegree.proof : Statements.stableFaltingsHeight_eq_arakelovDegree :=
  @Theorems.stableFaltingsHeight_eq_arakelovDegree
/-- info: 'Statements.stableFaltingsHeight_eq_arakelovDegree.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.stableFaltingsHeight_eq_arakelovDegree.proof

theorem Statements.lang_silverman.proof : Statements.lang_silverman := @Theorems.lang_silverman
/-- info: 'Statements.lang_silverman.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.lang_silverman.proof

theorem Statements.lang_silverman_explicit.proof : Statements.lang_silverman_explicit :=
  @Theorems.lang_silverman_explicit
/-- info: 'Statements.lang_silverman_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.lang_silverman_explicit.proof

theorem Statements.lang_silverman_bad_primes.proof : Statements.lang_silverman_bad_primes :=
  @Theorems.lang_silverman_bad_primes
/-- info: 'Statements.lang_silverman_bad_primes.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.lang_silverman_bad_primes.proof

theorem Statements.lang_silverman_regulator.proof : Statements.lang_silverman_regulator :=
  @Theorems.lang_silverman_regulator
/-- info: 'Statements.lang_silverman_regulator.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.lang_silverman_regulator.proof

theorem Statements.canonical_height_gap.proof : Statements.canonical_height_gap :=
  @Theorems.canonical_height_gap
/-- info: 'Statements.canonical_height_gap.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.canonical_height_gap.proof

theorem Statements.canonical_height_gap_explicit.proof : Statements.canonical_height_gap_explicit :=
  @Theorems.canonical_height_gap_explicit
/-- info: 'Statements.canonical_height_gap_explicit.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.canonical_height_gap_explicit.proof

theorem Statements.canonical_height_count.proof : Statements.canonical_height_count :=
  @Theorems.canonical_height_count
/-- info: 'Statements.canonical_height_count.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.canonical_height_count.proof

theorem Statements.tendsto_canonicalHeight.proof : Statements.tendsto_canonicalHeight :=
  @Theorems.tendsto_canonicalHeight
/-- info: 'Statements.tendsto_canonicalHeight.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.tendsto_canonicalHeight.proof

theorem Statements.canonicalHeight_parallelogram.proof : Statements.canonicalHeight_parallelogram :=
  @Theorems.canonicalHeight_parallelogram
/-- info: 'Statements.canonicalHeight_parallelogram.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.canonicalHeight_parallelogram.proof

theorem Statements.zilber_pink.proof : Statements.zilber_pink := @Theorems.zilber_pink
/-- info: 'Statements.zilber_pink.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.zilber_pink.proof

theorem Statements.zilber_pink_atypical.proof : Statements.zilber_pink_atypical :=
  @Theorems.zilber_pink_atypical
/-- info: 'Statements.zilber_pink_atypical.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.zilber_pink_atypical.proof

theorem Statements.zilber_pink_not_dense.proof : Statements.zilber_pink_not_dense :=
  @Theorems.zilber_pink_not_dense
/-- info: 'Statements.zilber_pink_not_dense.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.zilber_pink_not_dense.proof

theorem Statements.andre_oort.proof : Statements.andre_oort := @Theorems.andre_oort
/-- info: 'Statements.andre_oort.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.andre_oort.proof

theorem Statements.andre_oort_maximal.proof : Statements.andre_oort_maximal :=
  @Theorems.andre_oort_maximal
/-- info: 'Statements.andre_oort_maximal.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.andre_oort_maximal.proof

theorem Statements.zilber_pink_effective.proof : Statements.zilber_pink_effective :=
  @Theorems.zilber_pink_effective
/-- info: 'Statements.zilber_pink_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.zilber_pink_effective.proof

theorem Statements.shimura_exists_model.proof : Statements.shimura_exists_model :=
  @Theorems.shimura_exists_model
/-- info: 'Statements.shimura_exists_model.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.shimura_exists_model.proof

theorem Statements.zilber_pink_heights.proof : Statements.zilber_pink_heights :=
  @Theorems.zilber_pink_heights
/-- info: 'Statements.zilber_pink_heights.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.zilber_pink_heights.proof

theorem Statements.zilber_pink_polynomial.proof : Statements.zilber_pink_polynomial :=
  @Theorems.zilber_pink_polynomial
/-- info: 'Statements.zilber_pink_polynomial.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.zilber_pink_polynomial.proof

theorem Statements.zilber_pink_mixed.proof : Statements.zilber_pink_mixed :=
  @Theorems.zilber_pink_mixed
/-- info: 'Statements.zilber_pink_mixed.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.zilber_pink_mixed.proof

theorem Statements.zilber_pink_mixed_atypical.proof : Statements.zilber_pink_mixed_atypical :=
  @Theorems.zilber_pink_mixed_atypical
/-- info: 'Statements.zilber_pink_mixed_atypical.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.zilber_pink_mixed_atypical.proof

theorem Statements.zilber_pink_mixed_not_dense.proof : Statements.zilber_pink_mixed_not_dense :=
  @Theorems.zilber_pink_mixed_not_dense
/-- info: 'Statements.zilber_pink_mixed_not_dense.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.zilber_pink_mixed_not_dense.proof

theorem Statements.andre_oort_mixed.proof : Statements.andre_oort_mixed :=
  @Theorems.andre_oort_mixed
/-- info: 'Statements.andre_oort_mixed.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.andre_oort_mixed.proof

theorem Statements.andre_oort_mixed_maximal.proof : Statements.andre_oort_mixed_maximal :=
  @Theorems.andre_oort_mixed_maximal
/-- info: 'Statements.andre_oort_mixed_maximal.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.andre_oort_mixed_maximal.proof

theorem Statements.zilber_pink_mixed_effective.proof : Statements.zilber_pink_mixed_effective :=
  @Theorems.zilber_pink_mixed_effective
/-- info: 'Statements.zilber_pink_mixed_effective.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.zilber_pink_mixed_effective.proof

theorem Statements.zilber_pink_mixed_heights.proof : Statements.zilber_pink_mixed_heights :=
  @Theorems.zilber_pink_mixed_heights
/-- info: 'Statements.zilber_pink_mixed_heights.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.zilber_pink_mixed_heights.proof

theorem Statements.shimura_subvarieties.proof : Statements.shimura_subvarieties :=
  @Theorems.shimura_subvarieties
/-- info: 'Statements.shimura_subvarieties.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.shimura_subvarieties.proof

theorem Statements.shimura_congruence_subgroup.proof : Statements.shimura_congruence_subgroup :=
  @Theorems.shimura_congruence_subgroup
/-- info: 'Statements.shimura_congruence_subgroup.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.shimura_congruence_subgroup.proof

theorem Statements.mixed_shimura_subvarieties.proof : Statements.mixed_shimura_subvarieties :=
  @Theorems.mixed_shimura_subvarieties
/-- info: 'Statements.mixed_shimura_subvarieties.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mixed_shimura_subvarieties.proof

theorem Statements.exists_smoothCurve_isPlaneModel.proof : Statements.exists_smoothCurve_isPlaneModel :=
  @Theorems.exists_smoothCurve_isPlaneModel
/-- info: 'Statements.exists_smoothCurve_isPlaneModel.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_smoothCurve_isPlaneModel.proof

theorem Statements.exists_iso_of_isPlaneModel.proof : Statements.exists_iso_of_isPlaneModel :=
  @Theorems.exists_iso_of_isPlaneModel
/-- info: 'Statements.exists_iso_of_isPlaneModel.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_iso_of_isPlaneModel.proof

theorem Statements.exists_isPlaneModel_superelliptic.proof : Statements.exists_isPlaneModel_superelliptic :=
  @Theorems.exists_isPlaneModel_superelliptic
/-- info: 'Statements.exists_isPlaneModel_superelliptic.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_isPlaneModel_superelliptic.proof

theorem Statements.exists_isGoodOutside.proof : Statements.exists_isGoodOutside :=
  @Theorems.exists_isGoodOutside
/-- info: 'Statements.exists_isGoodOutside.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_isGoodOutside.proof

theorem Statements.riemannRoch_genus.proof : Statements.riemannRoch_genus :=
  @Theorems.riemannRoch_genus
/-- info: 'Statements.riemannRoch_genus.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.riemannRoch_genus.proof

theorem Statements.exists_isBaseChange.proof : Statements.exists_isBaseChange :=
  @Theorems.exists_isBaseChange
/-- info: 'Statements.exists_isBaseChange.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_isBaseChange.proof

theorem Statements.genus_eq_of_isBaseChange.proof : Statements.genus_eq_of_isBaseChange :=
  @Theorems.genus_eq_of_isBaseChange
/-- info: 'Statements.genus_eq_of_isBaseChange.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.genus_eq_of_isBaseChange.proof

theorem Statements.isModel_iff_fibres.proof : Statements.isModel_iff_fibres :=
  @Theorems.isModel_iff_fibres
/-- info: 'Statements.isModel_iff_fibres.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.isModel_iff_fibres.proof

theorem Statements.exists_isModel_localRing.proof : Statements.exists_isModel_localRing :=
  @Theorems.exists_isModel_localRing
/-- info: 'Statements.exists_isModel_localRing.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_isModel_localRing.proof

theorem Statements.isThick_spec.proof : Statements.isThick_spec := @Theorems.isThick_spec
/-- info: 'Statements.isThick_spec.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.isThick_spec.proof

theorem Statements.existsUnique_generator.proof : Statements.existsUnique_generator :=
  @Theorems.existsUnique_generator
/-- info: 'Statements.existsUnique_generator.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.existsUnique_generator.proof

theorem Statements.mass_pos_and_lt_top.proof : Statements.mass_pos_and_lt_top :=
  @Theorems.mass_pos_and_lt_top
/-- info: 'Statements.mass_pos_and_lt_top.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mass_pos_and_lt_top.proof

theorem Statements.integral_eq_mul_mass.proof : Statements.integral_eq_mul_mass :=
  @Theorems.integral_eq_mul_mass
/-- info: 'Statements.integral_eq_mul_mass.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.integral_eq_mul_mass.proof

theorem Statements.mem_globalSections_iff_local.proof : Statements.mem_globalSections_iff_local :=
  @Theorems.mem_globalSections_iff_local
/-- info: 'Statements.mem_globalSections_iff_local.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.mem_globalSections_iff_local.proof

theorem Statements.span_globalSections.proof : Statements.span_globalSections :=
  @Theorems.span_globalSections
/-- info: 'Statements.span_globalSections.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.span_globalSections.proof

theorem Statements.finrank_globalSections.proof : Statements.finrank_globalSections :=
  @Theorems.finrank_globalSections
/-- info: 'Statements.finrank_globalSections.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.finrank_globalSections.proof

theorem Statements.hodgeDegree_spec.proof : Statements.hodgeDegree_spec :=
  @Theorems.hodgeDegree_spec
/-- info: 'Statements.hodgeDegree_spec.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.hodgeDegree_spec.proof

theorem Statements.reductionWeight_le.proof : Statements.reductionWeight_le :=
  @Theorems.reductionWeight_le
/-- info: 'Statements.reductionWeight_le.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.reductionWeight_le.proof

theorem Statements.exists_isStable.proof : Statements.exists_isStable := @Theorems.exists_isStable
/-- info: 'Statements.exists_isStable.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_isStable.proof

theorem Statements.exists_isWeilFunction.proof : Statements.exists_isWeilFunction :=
  @Theorems.exists_isWeilFunction
/-- info: 'Statements.exists_isWeilFunction.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_isWeilFunction.proof

theorem Statements.finite_setOf_weilFunction_ne_zero.proof : Statements.finite_setOf_weilFunction_ne_zero :=
  @Theorems.finite_setOf_weilFunction_ne_zero
/-- info: 'Statements.finite_setOf_weilFunction_ne_zero.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.finite_setOf_weilFunction_ne_zero.proof

theorem Statements.proximity_add_truncatedCount_le_height.proof : Statements.proximity_add_truncatedCount_le_height :=
  @Theorems.proximity_add_truncatedCount_le_height
/-- info: 'Statements.proximity_add_truncatedCount_le_height.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.proximity_add_truncatedCount_le_height.proof

theorem Statements.exists_abs_height_sub_height_le.proof : Statements.exists_abs_height_sub_height_le :=
  @Theorems.exists_abs_height_sub_height_le
/-- info: 'Statements.exists_abs_height_sub_height_le.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_abs_height_sub_height_le.proof

theorem Statements.exists_presentation.proof : Statements.exists_presentation :=
  @Theorems.exists_presentation
/-- info: 'Statements.exists_presentation.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_presentation.proof

theorem Statements.isClosed_exceptional_and_ne_univ.proof : Statements.isClosed_exceptional_and_ne_univ :=
  @Theorems.isClosed_exceptional_and_ne_univ
/-- info: 'Statements.isClosed_exceptional_and_ne_univ.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.isClosed_exceptional_and_ne_univ.proof

theorem Statements.exists_hasModulus.proof : Statements.exists_hasModulus :=
  @Theorems.exists_hasModulus
/-- info: 'Statements.exists_hasModulus.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_hasModulus.proof

theorem Statements.neg_le_height_big.proof : Statements.neg_le_height_big :=
  @Theorems.neg_le_height_big
/-- info: 'Statements.neg_le_height_big.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.neg_le_height_big.proof

theorem Statements.exists_projectiveLine_vojta_terms.proof : Statements.exists_projectiveLine_vojta_terms :=
  @Theorems.exists_projectiveLine_vojta_terms
/-- info: 'Statements.exists_projectiveLine_vojta_terms.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_projectiveLine_vojta_terms.proof

theorem Statements.isLogGeneralType_empty_iff_isGeneralType.proof : Statements.isLogGeneralType_empty_iff_isGeneralType :=
  @Theorems.isLogGeneralType_empty_iff_isGeneralType
/-- info: 'Statements.isLogGeneralType_empty_iff_isGeneralType.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.isLogGeneralType_empty_iff_isGeneralType.proof

theorem Statements.not_isBrodyHyperbolic_projectiveLine.proof : Statements.not_isBrodyHyperbolic_projectiveLine :=
  @Theorems.not_isBrodyHyperbolic_projectiveLine
/-- info: 'Statements.not_isBrodyHyperbolic_projectiveLine.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.not_isBrodyHyperbolic_projectiveLine.proof

theorem Statements.isHyperbolicModulo_of_isBrodyHyperbolic.proof : Statements.isHyperbolicModulo_of_isBrodyHyperbolic :=
  @Theorems.isHyperbolicModulo_of_isBrodyHyperbolic
/-- info: 'Statements.isHyperbolicModulo_of_isBrodyHyperbolic.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.isHyperbolicModulo_of_isBrodyHyperbolic.proof

theorem Statements.eventually_algebraicPolySizeLE.proof : Statements.eventually_algebraicPolySizeLE :=
  @Theorems.eventually_algebraicPolySizeLE
/-- info: 'Statements.eventually_algebraicPolySizeLE.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.eventually_algebraicPolySizeLE.proof

theorem Statements.exists_eventually_isGenericPointOfSize.proof : Statements.exists_eventually_isGenericPointOfSize :=
  @Theorems.exists_eventually_isGenericPointOfSize
/-- info: 'Statements.exists_eventually_isGenericPointOfSize.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_eventually_isGenericPointOfSize.proof

theorem Statements.isLogGeneralType_projectiveLine_three_points.proof : Statements.isLogGeneralType_projectiveLine_three_points :=
  @Theorems.isLogGeneralType_projectiveLine_three_points
/-- info: 'Statements.isLogGeneralType_projectiveLine_three_points.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.isLogGeneralType_projectiveLine_three_points.proof

theorem Statements.exists_fermatCurve_isGeneralType.proof : Statements.exists_fermatCurve_isGeneralType :=
  @Theorems.exists_fermatCurve_isGeneralType
/-- info: 'Statements.exists_fermatCurve_isGeneralType.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_fermatCurve_isGeneralType.proof

theorem Statements.not_isGeneralType_projectiveSpace.proof : Statements.not_isGeneralType_projectiveSpace :=
  @Theorems.not_isGeneralType_projectiveSpace
/-- info: 'Statements.not_isGeneralType_projectiveSpace.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.not_isGeneralType_projectiveSpace.proof

theorem Statements.dominatesGeneralType_cone.proof : Statements.dominatesGeneralType_cone :=
  @Theorems.dominatesGeneralType_cone
/-- info: 'Statements.dominatesGeneralType_cone.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.dominatesGeneralType_cone.proof

theorem Statements.special_orbit_iff_exists_commutative.proof : Statements.special_orbit_iff_exists_commutative :=
  @Theorems.special_orbit_iff_exists_commutative
/-- info: 'Statements.special_orbit_iff_exists_commutative.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.special_orbit_iff_exists_commutative.proof

theorem Statements.exists_siegel_datum.proof : Statements.exists_siegel_datum :=
  @Theorems.exists_siegel_datum
/-- info: 'Statements.exists_siegel_datum.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_siegel_datum.proof

theorem Statements.exists_modularCurve_datum.proof : Statements.exists_modularCurve_datum :=
  @Theorems.exists_modularCurve_datum
/-- info: 'Statements.exists_modularCurve_datum.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_modularCurve_datum.proof

theorem Statements.exists_mixedShimura_torus.proof : Statements.exists_mixedShimura_torus :=
  @Theorems.exists_mixedShimura_torus
/-- info: 'Statements.exists_mixedShimura_torus.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_mixedShimura_torus.proof

theorem Statements.exists_mixedShimura_ellipticFamily.proof : Statements.exists_mixedShimura_ellipticFamily :=
  @Theorems.exists_mixedShimura_ellipticFamily
/-- info: 'Statements.exists_mixedShimura_ellipticFamily.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_mixedShimura_ellipticFamily.proof

theorem Statements.fermatHypersurface_hasGoodReduction.proof : Statements.fermatHypersurface_hasGoodReduction :=
  @Theorems.fermatHypersurface_hasGoodReduction
/-- info: 'Statements.fermatHypersurface_hasGoodReduction.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.fermatHypersurface_hasGoodReduction.proof

theorem Statements.projectiveSpace_isSmoothVariety.proof : Statements.projectiveSpace_isSmoothVariety :=
  @Theorems.projectiveSpace_isSmoothVariety
/-- info: 'Statements.projectiveSpace_isSmoothVariety.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.projectiveSpace_isSmoothVariety.proof

theorem Statements.exists_isGenericZero.proof : Statements.exists_isGenericZero :=
  @Theorems.exists_isGenericZero
/-- info: 'Statements.exists_isGenericZero.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.exists_isGenericZero.proof

theorem Statements.isOfGeneralType_of_isCanonicallyPolarised.proof : Statements.isOfGeneralType_of_isCanonicallyPolarised :=
  @Theorems.isOfGeneralType_of_isCanonicallyPolarised
/-- info: 'Statements.isOfGeneralType_of_isCanonicallyPolarised.proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Statements.isOfGeneralType_of_isCanonicallyPolarised.proof

/-! ## Extras -/

/-- info: 'HermitianDatum.exists_model_isDefinedOverAlgebraicNumbers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HermitianDatum.exists_model_isDefinedOverAlgebraicNumbers

/-- info: 'HermitianDatum.IsFaithful.exists_isPrincipal_forall_isMarking' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HermitianDatum.IsFaithful.exists_isPrincipal_forall_isMarking

/-- info: 'HermitianDatum.exists_level_isOfGeneralType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HermitianDatum.exists_level_isOfGeneralType

/-- info: 'HermitianDatum.CongruenceTower.map_le_map_derivedGaloisLieAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HermitianDatum.CongruenceTower.map_le_map_derivedGaloisLieAlgebra

/-- info: 'HermitianDatum.CongruenceTower.complexSpan_derivedMumfordTateAlgebra_le_galoisLieAlgebraAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HermitianDatum.CongruenceTower.complexSpan_derivedMumfordTateAlgebra_le_galoisLieAlgebraAt

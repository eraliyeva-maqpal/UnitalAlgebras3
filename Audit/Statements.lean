import UnitalAlgebras3
import Lean

/-!
For every statement of the paper: the Lean declarations, their file, their axioms and the cited
hypotheses (`Theorem5Existence`, `EKLemma3`) occurring in their statements.

Run: `lake env lean Audit/Statements.lean`
-/

open Lean Elab Command

def items : List (String × List Name) := [
  ("Def 1", [`withXi]),
  ("Lemma 2", [`lemma2]),
  ("Lemma 3", [`lemma3]),
  ("Cor 4", [`corollary4_i, `corollary4_ii, `corollary4_iii]),
  ("Thm 5", [`theorem5, `theorem5_isomorphic_iff, `theorem5_kernel]),
  ("Lemma 6", [`lemma6_A, `lemma6_B, `lemma6_C, `detBar_gT, `detBar_sigma, `lemma6_D, `lemma6_E,
    `lemma6_F, `lemma6_G, `lemma6_H_A08, `lemma6_H_A09, `lemma6_H_A10, `lemma6_I, `lemma6_cross]),
  ("Prop 7", [`proposition7_existence, `proposition7_type, `proposition7_isomorphic_iff]),
  ("Prop 8", [`proposition8_existence, `proposition8_type, `proposition8_isomorphic_iff]),
  ("Prop 9", [`proposition9_existence, `proposition9_type, `proposition9_isomorphic_iff]),
  ("Prop 10", [`proposition10_existence, `proposition10_type, `proposition10_isomorphic_iff]),
  ("Thm 11", [`mainTheorem, `mainTheorem_existence, `mainTheorem_isomorphic_iff,
    `MainAlg.mult_eq_tbl]),
  ("Rem 12", [`remark12_multEquiv, `remark12_finrank_mult, `remark12_mapEquiv,
    `remark12_finrank_maps]),
  ("Rem 13", [`mu_unitization, `remark13_symm, `remark13_bracket, `remark13_iso, `remark13_type,
    `remark13_pairwise, `remark13_half]),
  ("Lemma 14", [`lemma14_A, `lemma14_B]),
  ("Cor 15", [`corollary15, `corollary15_list, `corollary15_noncomm, `corollary15_models,
    `corollary15_T2_explicit]),
  ("Cor 16", [`corollary16_A, `corollary16_B, `corollary16_C]),
  ("Cor 17", [`corollary17_A, `corollary17_B, `corollary17_B_list, `corollary17_B_noncomm]),
  ("Cor 18", [`corollary18_A, `corollary18_B, `corollary18_C]),
  ("Lemma 19", [`lemma19_A, `lemma19_B]),
  ("Thm 20", [`theorem20, `theorem20_A, `theorem20_B, `table4_simple]),
  ("Thm 21", [`theorem21_i, `theorem21_ii]),
  ("U1 abstract: count", [`abstract_count, `MainAlg.ext_index_params,
    `MainAlg.exists_index_params]),
  ("U2 abstract: commutative", [`abstract_commutative]),
  ("U3 intro (A)", [`intro_A_determined, `intro_A_orbits, `intro_A_classification]),
  ("U4 intro (B)", [`intro_B_T2, `intro_B_assosymmetric, `intro_B_semiAlternative,
    `intro_B_flexible, `intro_B_powerAssociative]),
  ("U5 intro (C)", [`intro_C_simple, `intro_C_idempotents]),
  ("U7 1.1 products", [`symm_unital_commutative, `bracket_self, `bracket_unit,
    `mul_eq_symm_add_bracket]),
  ("U8 1.1 A[xi]", [`withXi_properties]),
  ("U9 1.1 det", [`detBar_eq]),
  ("U10 1.2 tau", [`tau_unit, `tau_iso]),
  ("U11 1.2 V", [`tau_eq_two_trace_symm, `canonComp_symm]),
  ("U12 1.2 kernel", [`mul_eq_phi_smul_add_mu, `phi_mu_unique, `finrank_canonComp, `mu_traceless,
    `symm_mu]),
  ("U13 1.2 type", [`kernelModel_isCommutative, `kernelModel_traceless, `type_existsUnique,
    `type_invariant]),
  ("U14 1.2 skew part", [`mu_skew]),
  ("U16 1.3 V spanned", [`canonComp_eq_span_e2_e3, `canonComp_eq_span_D]),
  ("U17 1.3 phi", [`theorem5_iso_kernel_phi]),
  ("U18 2 invariance", [`section2_map_unit_canonComp, `section2_invariant,
    `section2_invariant_star]),
  ("U19 3.1 definitions", [`IsAssociative, `IsAssosymmetric, `IsSemiAlternative, `IsLeftSymmetric,
    `IsAntiflexible, `IsFlexible, `IsNoncommJordan, `IsPowerAssociative, `IsThirdPowerAssociative,
    `IsJordanAdmissible]),
  ("U20 3.1 [pop]", [`corollary17_B]),
  ("U21 3.1 inclusions", [`IsAssociative.isAssosymmetric, `IsAssosymmetric.isLeftSymmetric,
    `IsAssosymmetric.isAntiflexible, `IsAssociative.isNoncommJordan, `IsNoncommJordan.isFlexible,
    `IsFlexible.isThirdPowerAssociative, `IsNoncommJordan.isPowerAssociative_withXi,
    `IsPowerAssociative.isJordanAdmissible_withXi]),
  ("U22 3.1 commutator", [`bracket_withXi]),
  ("U23 table 1", [`table1_correct]),
  ("U24 table 2", [`table2_correct]),
  ("U25 table 3", [`table3_correct]),
  ("U26 3.2 definitions", [`IsCharacter, `IsCharacter.eq_charMap, `IsGeneratedByIdempotents]),
  ("U27 3.2 table", [`table4_correct]),
  ("N1 [Popov] general", [`popov_general, `IsFlexible.jordan_symm_eq]),
  ("N2 NJ in PA general", [`IsJordan.isPowerAssociative, `IsNoncommJordan.isPowerAssociative]),
  ("N3 [EK, Lemma 3]", [`lemma3_traceless, `ekLemma3, `exists_kernel, `kernelModel_iso_eq]),
  ("N4 Thm 5 existence", [`theorem5Existence, `commTable_classify]),
  ("N5 Rem 12", [`remark12_groupEquiv, `remark12_isOpen, `remark12_dense, `remark12_count,
    `remark12_family_injective, `remark12_class_card]),
  ("N6 footnote, Rem 13 [KV]", [`D4_classD, `D4_not_in_list, `D4_pairwise, `lemma7_lost_case,
    `E3_duplicate, `E3_ne, `neg_one_mem_reps, `KV_theorem3_uniqueness_fails]),
  ("N7 unconditional", [`Final.intro_A_classification, `Final.intro_B_T2,
    `Final.intro_B_semiAlternative, `Final.intro_B_assosymmetric, `Final.intro_B_flexible,
    `Final.intro_B_powerAssociative, `Final.corollary4_i, `Final.type_existsUnique,
    `Final.type_invariant, `Final.theorem5, `Final.proposition7_existence,
    `Final.proposition8_existence, `Final.proposition9_existence, `Final.proposition10_existence,
    `Final.mainTheorem_existence, `Final.mainTheorem, `Final.corollary15,
    `Final.corollary15_noncomm, `Final.corollary16_A, `Final.corollary17_A,
    `Final.corollary17_B])]

run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let short (n : Name) := n.replacePrefix `UnitalAlgebras3 .anonymous
  let hyps : List Name := [`UnitalAlgebras3.Theorem5Existence, `UnitalAlgebras3.EKLemma3]
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (item, ns) in items do
    let mut out := s!"{item}:"
    for n in ns do
      let full := `UnitalAlgebras3 ++ n
      let some ci := env.find? full | throwError "MISSING {full}"
      let some i := env.getModuleIdxFor? full | throwError "no module {full}"
      let axs ← liftCoreM (collectAxioms full)
      let proves := hyps.filter fun h => ci.type.isConstOf h
      let h := (hyps.filter fun h => ci.type.getUsedConstants.contains h).filter (!proves.contains ·)
      let a := if axs.isEmpty then "none" else if axs.all std.contains then
        s!"standard {axs.size}" else s!"NONSTANDARD {axs}"
      out := out ++ s!"\n  {n} | {short mods[i.toNat]!} | {a}" ++
        (if h.isEmpty then "" else s!" | HYP {h.map short}") ++
        (if proves.isEmpty then "" else s!" | PROVES {proves.map short}")
    logInfo out
  -- all theorems of the project whose statement contains a cited hypothesis
  for h in hyps do
    let mut l : Array Name := #[]
    for (n, ci) in env.constants.map₁.toList do
      let some i := env.getModuleIdxFor? n | continue
      unless (`UnitalAlgebras3).isPrefixOf mods[i.toNat]! do continue
      if ci matches .thmInfo _ then
        if ci.type.getUsedConstants.contains h && !ci.type.isConstOf h then l := l.push (short n)
    logInfo s!"theorems with hypothesis {short h} ({l.size}): {l.qsort Name.lt}"
    -- each of them has an unconditional version `Final.<name>` without any cited hypothesis
    for n in l do
      let fin := `UnitalAlgebras3.Final ++ n
      let some cf := env.find? fin | throwError "NO UNCONDITIONAL VERSION of {n}"
      if hyps.any (fun h' => cf.type.getUsedConstants.contains h') then
        throwError "Final.{n} still has a cited hypothesis"
      let axs ← liftCoreM (collectAxioms fin)
      unless axs.all std.contains do throwError "Final.{n}: NONSTANDARD {axs}"
    logInfo s!"all {l.size} have an unconditional version Final.* (standard axioms only)"
  -- independence of the list of [KV]: no declaration outside `Volkov.lean` uses one from it
  let volkov := `UnitalAlgebras3.Volkov
  let mut checked := 0
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    let mn := mods[i.toNat]!
    unless (`UnitalAlgebras3).isPrefixOf mn do continue
    if mn == volkov || mn == `UnitalAlgebras3 then continue
    checked := checked + 1
    let used := ci.type.getUsedConstants ++ ((ci.value?.map (·.getUsedConstants)).getD #[])
    for c in used do
      if let some j := env.getModuleIdxFor? c then
        if mods[j.toNat]! == volkov then throwError "{n} uses {c} from Volkov.lean"
  logInfo s!"independence of [KV]: none of the {checked} declarations outside Volkov.lean uses a declaration of Volkov.lean"

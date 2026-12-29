/-
  Challenge — Palomar Flagship Theorem & Axiom-Pin Suite for Argon2CodeCert.
  Mirrors all 79 public theorems 1:1 with anonymous `example` blocks and `#guard_msgs` axiom pins.
  Axiom ceiling: strictly <= {propext} (0 Classical.choice, 0 Quot.sound, 0 sorryAx).
-/

import Argon2CodeCert

example := @Argon2CodeCert.BugInjection.M01_ParamsFloorBypass.clean_satisfies_spec
/-- info: 'Argon2CodeCert.BugInjection.M01_ParamsFloorBypass.clean_satisfies_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.BugInjection.M01_ParamsFloorBypass.clean_satisfies_spec

example := @Argon2CodeCert.BugInjection.M01_ParamsFloorBypass.disproof_buggy_violates_spec
/-- info: 'Argon2CodeCert.BugInjection.M01_ParamsFloorBypass.disproof_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.BugInjection.M01_ParamsFloorBypass.disproof_buggy_violates_spec

example := @Argon2CodeCert.BugInjection.M01_ParamsFloorBypass.nonvacuity_clean_ne_buggy
/-- info: 'Argon2CodeCert.BugInjection.M01_ParamsFloorBypass.nonvacuity_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.BugInjection.M01_ParamsFloorBypass.nonvacuity_clean_ne_buggy

example := @Argon2CodeCert.BugInjection.M02_Argon2idPass0Bypass.clean_satisfies_spec
/-- info: 'Argon2CodeCert.BugInjection.M02_Argon2idPass0Bypass.clean_satisfies_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.BugInjection.M02_Argon2idPass0Bypass.clean_satisfies_spec

example := @Argon2CodeCert.BugInjection.M02_Argon2idPass0Bypass.disproof_buggy_violates_spec
/-- info: 'Argon2CodeCert.BugInjection.M02_Argon2idPass0Bypass.disproof_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.BugInjection.M02_Argon2idPass0Bypass.disproof_buggy_violates_spec

example := @Argon2CodeCert.BugInjection.M02_Argon2idPass0Bypass.nonvacuity_clean_ne_buggy
/-- info: 'Argon2CodeCert.BugInjection.M02_Argon2idPass0Bypass.nonvacuity_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.BugInjection.M02_Argon2idPass0Bypass.nonvacuity_clean_ne_buggy

example := @Argon2CodeCert.BugInjection.M03_H0LenPrefixDrop.clean_satisfies_spec
/-- info: 'Argon2CodeCert.BugInjection.M03_H0LenPrefixDrop.clean_satisfies_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.BugInjection.M03_H0LenPrefixDrop.clean_satisfies_spec

example := @Argon2CodeCert.BugInjection.M03_H0LenPrefixDrop.disproof_buggy_violates_spec
/-- info: 'Argon2CodeCert.BugInjection.M03_H0LenPrefixDrop.disproof_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.BugInjection.M03_H0LenPrefixDrop.disproof_buggy_violates_spec

example := @Argon2CodeCert.BugInjection.M03_H0LenPrefixDrop.nonvacuity_clean_ne_buggy
/-- info: 'Argon2CodeCert.BugInjection.M03_H0LenPrefixDrop.nonvacuity_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.BugInjection.M03_H0LenPrefixDrop.nonvacuity_clean_ne_buggy

example := @Argon2CodeCert.BugInjection.M04_RefWindowOob.clean_satisfies_spec
/-- info: 'Argon2CodeCert.BugInjection.M04_RefWindowOob.clean_satisfies_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.BugInjection.M04_RefWindowOob.clean_satisfies_spec

example := @Argon2CodeCert.BugInjection.M04_RefWindowOob.disproof_buggy_violates_spec
/-- info: 'Argon2CodeCert.BugInjection.M04_RefWindowOob.disproof_buggy_violates_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.BugInjection.M04_RefWindowOob.disproof_buggy_violates_spec

example := @Argon2CodeCert.BugInjection.M04_RefWindowOob.nonvacuity_clean_ne_buggy
/-- info: 'Argon2CodeCert.BugInjection.M04_RefWindowOob.nonvacuity_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.BugInjection.M04_RefWindowOob.nonvacuity_clean_ne_buggy

example := @Argon2CodeCert.BugInjection.all_bug_slots_count_4
/-- info: 'Argon2CodeCert.BugInjection.all_bug_slots_count_4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.BugInjection.all_bug_slots_count_4

example := @Argon2CodeCert.BugInjection.all_bug_slots_pass
/-- info: 'Argon2CodeCert.BugInjection.all_bug_slots_pass' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.BugInjection.all_bug_slots_pass

example := @Argon2CodeCert.Proofs.addressingModeVectors_counts
/-- info: 'Argon2CodeCert.Proofs.addressingModeVectors_counts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.addressingModeVectors_counts

example := @Argon2CodeCert.Proofs.argon2_end_to_end_security_sound
/-- info: 'Argon2CodeCert.Proofs.argon2_end_to_end_security_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.argon2_end_to_end_security_sound

example := @Argon2CodeCert.Proofs.argon2_nonvacuity_full_spec_inhabited
/-- info: 'Argon2CodeCert.Proofs.argon2_nonvacuity_full_spec_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.argon2_nonvacuity_full_spec_inhabited

example := @Argon2CodeCert.Proofs.argon2d_never_data_independent
/-- info: 'Argon2CodeCert.Proofs.argon2d_never_data_independent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.argon2d_never_data_independent

example := @Argon2CodeCert.Proofs.argon2i_always_data_independent
/-- info: 'Argon2CodeCert.Proofs.argon2i_always_data_independent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.argon2i_always_data_independent

example := @Argon2CodeCert.Proofs.argon2id_later_pass_data_dependent
/-- info: 'Argon2CodeCert.Proofs.argon2id_later_pass_data_dependent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.argon2id_later_pass_data_dependent

example := @Argon2CodeCert.Proofs.argon2id_pass0_first_half_data_independent
/-- info: 'Argon2CodeCert.Proofs.argon2id_pass0_first_half_data_independent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.argon2id_pass0_first_half_data_independent

example := @Argon2CodeCert.Proofs.argon2id_pass0_second_half_data_dependent
/-- info: 'Argon2CodeCert.Proofs.argon2id_pass0_second_half_data_dependent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.argon2id_pass0_second_half_data_dependent

example := @Argon2CodeCert.Proofs.argon2id_pass0_trace_safe
/-- info: 'Argon2CodeCert.Proofs.argon2id_pass0_trace_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.argon2id_pass0_trace_safe

example := @Argon2CodeCert.Proofs.argon2id_post_first_half_data_dependent
/-- info: 'Argon2CodeCert.Proofs.argon2id_post_first_half_data_dependent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.argon2id_post_first_half_data_dependent

example := @Argon2CodeCert.Proofs.argon2id_side_channel_split_spec_sound
/-- info: 'Argon2CodeCert.Proofs.argon2id_side_channel_split_spec_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.argon2id_side_channel_split_spec_sound

example := @Argon2CodeCert.Proofs.blockCount_eq_p_mul_lane
/-- info: 'Argon2CodeCert.Proofs.blockCount_eq_p_mul_lane' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.blockCount_eq_p_mul_lane

example := @Argon2CodeCert.Proofs.blockCount_ge_8p
/-- info: 'Argon2CodeCert.Proofs.blockCount_ge_8p' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.blockCount_ge_8p

example := @Argon2CodeCert.Proofs.blockCount_le_m
/-- info: 'Argon2CodeCert.Proofs.blockCount_le_m' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.blockCount_le_m

example := @Argon2CodeCert.Proofs.encodeH0Full_injective_pwd_salt
/-- info: 'Argon2CodeCert.Proofs.encodeH0Full_injective_pwd_salt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.encodeH0Full_injective_pwd_salt

example := @Argon2CodeCert.Proofs.encodeH0Pair_injective
/-- info: 'Argon2CodeCert.Proofs.encodeH0Pair_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.encodeH0Pair_injective

example := @Argon2CodeCert.Proofs.encodeLE32Prefixed_prefix_injective
/-- info: 'Argon2CodeCert.Proofs.encodeLE32Prefixed_prefix_injective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.encodeLE32Prefixed_prefix_injective

example := @Argon2CodeCert.Proofs.encodeLengthPrefixed_prefix_injective
/-- info: 'Argon2CodeCert.Proofs.encodeLengthPrefixed_prefix_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.encodeLengthPrefixed_prefix_injective

example := @Argon2CodeCert.Proofs.golden_corpus_balanced_160
/-- info: 'Argon2CodeCert.Proofs.golden_corpus_balanced_160' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.golden_corpus_balanced_160

example := @Argon2CodeCert.Proofs.h0HPrimeVectors_counts
/-- info: 'Argon2CodeCert.Proofs.h0HPrimeVectors_counts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.h0HPrimeVectors_counts

example := @Argon2CodeCert.Proofs.h0_and_hprime_binding_spec_sound
/-- info: 'Argon2CodeCert.Proofs.h0_and_hprime_binding_spec_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.h0_and_hprime_binding_spec_sound

example := @Argon2CodeCert.Proofs.h0_no_ab_cd_abc_d_collision
/-- info: 'Argon2CodeCert.Proofs.h0_no_ab_cd_abc_d_collision' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.h0_no_ab_cd_abc_d_collision

example := @Argon2CodeCert.Proofs.hPrime_long_exact_len
/-- info: 'Argon2CodeCert.Proofs.hPrime_long_exact_len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.hPrime_long_exact_len

example := @Argon2CodeCert.Proofs.hPrime_long_final_chunk_in_33_64
/-- info: 'Argon2CodeCert.Proofs.hPrime_long_final_chunk_in_33_64' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.hPrime_long_final_chunk_in_33_64

example := @Argon2CodeCert.Proofs.hPrime_rejects_gt_max
/-- info: 'Argon2CodeCert.Proofs.hPrime_rejects_gt_max' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.hPrime_rejects_gt_max

example := @Argon2CodeCert.Proofs.hPrime_rejects_zero
/-- info: 'Argon2CodeCert.Proofs.hPrime_rejects_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.hPrime_rejects_zero

example := @Argon2CodeCert.Proofs.hPrime_short_exact_len
/-- info: 'Argon2CodeCert.Proofs.hPrime_short_exact_len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.hPrime_short_exact_len

example := @Argon2CodeCert.Proofs.laneLength_eq_four_mul_seg
/-- info: 'Argon2CodeCert.Proofs.laneLength_eq_four_mul_seg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.laneLength_eq_four_mul_seg

example := @Argon2CodeCert.Proofs.laneLength_ge_eight
/-- info: 'Argon2CodeCert.Proofs.laneLength_ge_eight' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.laneLength_ge_eight

example := @Argon2CodeCert.Proofs.le32_roundtrip
/-- info: 'Argon2CodeCert.Proofs.le32_roundtrip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.le32_roundtrip

example := @Argon2CodeCert.Proofs.mapQuadratic_exact_partition
/-- info: 'Argon2CodeCert.Proofs.mapQuadratic_exact_partition' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.mapQuadratic_exact_partition

example := @Argon2CodeCert.Proofs.mapQuadratic_lt_w
/-- info: 'Argon2CodeCert.Proofs.mapQuadratic_lt_w' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.mapQuadratic_lt_w

example := @Argon2CodeCert.Proofs.mapQuadratic_no_underflow
/-- info: 'Argon2CodeCert.Proofs.mapQuadratic_no_underflow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.mapQuadratic_no_underflow

example := @Argon2CodeCert.Proofs.mapQuadratic_u64_no_overflow
/-- info: 'Argon2CodeCert.Proofs.mapQuadratic_u64_no_overflow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.mapQuadratic_u64_no_overflow

example := @Argon2CodeCert.Proofs.paramsSegmentVectors_counts
/-- info: 'Argon2CodeCert.Proofs.paramsSegmentVectors_counts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.paramsSegmentVectors_counts

example := @Argon2CodeCert.Proofs.params_accepts_valid
/-- info: 'Argon2CodeCert.Proofs.params_accepts_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.params_accepts_valid

example := @Argon2CodeCert.Proofs.params_rejects_m_lt_8
/-- info: 'Argon2CodeCert.Proofs.params_rejects_m_lt_8' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.params_rejects_m_lt_8

example := @Argon2CodeCert.Proofs.params_rejects_m_lt_8p
/-- info: 'Argon2CodeCert.Proofs.params_rejects_m_lt_8p' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.params_rejects_m_lt_8p

example := @Argon2CodeCert.Proofs.params_rejects_p_gt_max
/-- info: 'Argon2CodeCert.Proofs.params_rejects_p_gt_max' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.params_rejects_p_gt_max

example := @Argon2CodeCert.Proofs.params_rejects_p_lt_1
/-- info: 'Argon2CodeCert.Proofs.params_rejects_p_lt_1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.params_rejects_p_lt_1

example := @Argon2CodeCert.Proofs.params_rejects_t_lt_1
/-- info: 'Argon2CodeCert.Proofs.params_rejects_t_lt_1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.params_rejects_t_lt_1

example := @Argon2CodeCert.Proofs.params_rejects_tag_lt_4
/-- info: 'Argon2CodeCert.Proofs.params_rejects_tag_lt_4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.params_rejects_tag_lt_4

example := @Argon2CodeCert.Proofs.params_rejects_zero_p
/-- info: 'Argon2CodeCert.Proofs.params_rejects_zero_p' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.params_rejects_zero_p

example := @Argon2CodeCert.Proofs.params_rejects_zero_t
/-- info: 'Argon2CodeCert.Proofs.params_rejects_zero_t' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.params_rejects_zero_t

example := @Argon2CodeCert.Proofs.parseAlgName_roundtrip
/-- info: 'Argon2CodeCert.Proofs.parseAlgName_roundtrip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.parseAlgName_roundtrip

example := @Argon2CodeCert.Proofs.parseVerCode_roundtrip
/-- info: 'Argon2CodeCert.Proofs.parseVerCode_roundtrip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.parseVerCode_roundtrip

example := @Argon2CodeCert.Proofs.refGlobalIndex_lt_blockCount
/-- info: 'Argon2CodeCert.Proofs.refGlobalIndex_lt_blockCount' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.refGlobalIndex_lt_blockCount

example := @Argon2CodeCert.Proofs.refGlobalIndex_ne_curGlobalIndex
/-- info: 'Argon2CodeCert.Proofs.refGlobalIndex_ne_curGlobalIndex' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.refGlobalIndex_ne_curGlobalIndex

example := @Argon2CodeCert.Proofs.refLaneIndex_lt_laneLen
/-- info: 'Argon2CodeCert.Proofs.refLaneIndex_lt_laneLen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.refLaneIndex_lt_laneLen

example := @Argon2CodeCert.Proofs.refLaneIndex_ne_cur_sameLane
/-- info: 'Argon2CodeCert.Proofs.refLaneIndex_ne_cur_sameLane' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.refLaneIndex_ne_cur_sameLane

example := @Argon2CodeCert.Proofs.refLaneIndex_slice_ne_cur_otherLane
/-- info: 'Argon2CodeCert.Proofs.refLaneIndex_slice_ne_cur_otherLane' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.refLaneIndex_slice_ne_cur_otherLane

example := @Argon2CodeCert.Proofs.refLaneOf_lt_p
/-- info: 'Argon2CodeCert.Proofs.refLaneOf_lt_p' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.refLaneOf_lt_p

example := @Argon2CodeCert.Proofs.refWindowVectors_counts
/-- info: 'Argon2CodeCert.Proofs.refWindowVectors_counts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.refWindowVectors_counts

example := @Argon2CodeCert.Proofs.ref_block_window_no_overwrite_spec_sound
/-- info: 'Argon2CodeCert.Proofs.ref_block_window_no_overwrite_spec_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.ref_block_window_no_overwrite_spec_sound

example := @Argon2CodeCert.Proofs.referenceAreaSize_pos
/-- info: 'Argon2CodeCert.Proofs.referenceAreaSize_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.referenceAreaSize_pos

example := @Argon2CodeCert.Proofs.rfc9106KatVectors_counts
/-- info: 'Argon2CodeCert.Proofs.rfc9106KatVectors_counts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.rfc9106KatVectors_counts

example := @Argon2CodeCert.Proofs.rfc9106_params_segment_spec_sound
/-- info: 'Argon2CodeCert.Proofs.rfc9106_params_segment_spec_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.rfc9106_params_segment_spec_sound

example := @Argon2CodeCert.Proofs.segmentIsolation_always_ok
/-- info: 'Argon2CodeCert.Proofs.segmentIsolation_always_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.segmentIsolation_always_ok

example := @Argon2CodeCert.Proofs.segmentLengthClamped_eq_segmentLength
/-- info: 'Argon2CodeCert.Proofs.segmentLengthClamped_eq_segmentLength' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.segmentLengthClamped_eq_segmentLength

example := @Argon2CodeCert.Proofs.segmentLength_ge_two
/-- info: 'Argon2CodeCert.Proofs.segmentLength_ge_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.segmentLength_ge_two

example := @Argon2CodeCert.Proofs.version_0x10_never_xors
/-- info: 'Argon2CodeCert.Proofs.version_0x10_never_xors' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.version_0x10_never_xors

example := @Argon2CodeCert.Proofs.version_0x13_pass_gt0_xors
/-- info: 'Argon2CodeCert.Proofs.version_0x13_pass_gt0_xors' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.version_0x13_pass_gt0_xors

example := @Argon2CodeCert.Proofs.version_pass0_always_overwrites
/-- info: 'Argon2CodeCert.Proofs.version_pass0_always_overwrites' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.version_pass0_always_overwrites

example := @Argon2CodeCert.Proofs.writeLE32_injective
/-- info: 'Argon2CodeCert.Proofs.writeLE32_injective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.writeLE32_injective

example := @Argon2CodeCert.Proofs.writeLE32_length
/-- info: 'Argon2CodeCert.Proofs.writeLE32_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Argon2CodeCert.Proofs.writeLE32_length

import BFormationLean

/-! For every headline theorem: its statement as Lean reads it, and the axioms its proof uses.
Run from this folder, after `lake build`:  lake env lean Audit.lean -/

#check @digits_mod_five
#print axioms digits_mod_five
#check @digits_distinct_mod_five
#print axioms digits_distinct_mod_five
#check @BFormation.res_injective
#print axioms BFormation.res_injective
#check @BFormation.decode_pos
#print axioms BFormation.decode_pos
#check @BFormation.pos_injective
#print axioms BFormation.pos_injective
#check @BFormation.prop6
#print axioms BFormation.prop6
#check @BFormation.drawn_join
#print axioms BFormation.drawn_join
#check @BFormation.drawn_join_no_check
#print axioms BFormation.drawn_join_no_check
#check @BFormation.tail_diff_mul_four
#print axioms BFormation.tail_diff_mul_four
#check @BFormation.tail_ne
#print axioms BFormation.tail_ne
#check @BFormation.no_quarter_turn_between_tails
#print axioms BFormation.no_quarter_turn_between_tails
#check @BFormation.meeting_tails_not_quarter_turn
#print axioms BFormation.meeting_tails_not_quarter_turn
#check @BFormation.spine_step
#print axioms BFormation.spine_step
#check @BFormation.spine_sum
#print axioms BFormation.spine_sum
#check @BFormation.axis_counts_mod3
#print axioms BFormation.axis_counts_mod3
#check @BFormation.ringPair_count
#print axioms BFormation.ringPair_count
#check @BFormation.others_far
#print axioms BFormation.others_far
#check @BFormation.ring_gap_lower
#print axioms BFormation.ring_gap_lower
#check @BFormation.depth_lower
#print axioms BFormation.depth_lower
#check @BFormation.depth_attained
#print axioms BFormation.depth_attained
#check @BFormation.depth_nonneg
#print axioms BFormation.depth_nonneg
#check @BFormation.depth_dist
#print axioms BFormation.depth_dist
#check @BFormation.threshold
#print axioms BFormation.threshold
#check @BFormation.DustK.join_gap
#print axioms BFormation.DustK.join_gap
#check @BFormation.DustK.join_apart
#print axioms BFormation.DustK.join_apart
#check @BFormation.DustK.colour_flip
#print axioms BFormation.DustK.colour_flip
#check @BFormation.DustK.tails_opposite
#print axioms BFormation.DustK.tails_opposite
#check @BFormation.DustK.walk_odd
#print axioms BFormation.DustK.walk_odd
#check @BFormation.DustK.gap_parity
#print axioms BFormation.DustK.gap_parity
#check @BFormation.DustK.contact_gap_parity
#print axioms BFormation.DustK.contact_gap_parity
#check @BFormation.DustK.tails_not_qturn
#print axioms BFormation.DustK.tails_not_qturn
#check @BFormation.DustK.contact_walk_ge_three
#print axioms BFormation.DustK.contact_walk_ge_three
#check @BFormation.Clock.gap_bound
#print axioms BFormation.Clock.gap_bound
#check @BFormation.DustK.checkAll_0
#print axioms BFormation.DustK.checkAll_0
#check @BFormation.DustK.checkAll_1
#print axioms BFormation.DustK.checkAll_1
#check @BFormation.DustK.checkAll_2
#print axioms BFormation.DustK.checkAll_2
#check @BFormation.DustK.checkAll_3
#print axioms BFormation.DustK.checkAll_3
#check @BFormation.DustK.chData_eq
#print axioms BFormation.DustK.chData_eq
#check @BFormation.DustK.cover
#print axioms BFormation.DustK.cover
#check @BFormation.DustK.closed
#print axioms BFormation.DustK.closed
#check @BFormation.DustK.img_length
#print axioms BFormation.DustK.img_length
#check @BFormation.DustK.pos_even
#print axioms BFormation.DustK.pos_even
#check @BFormation.DustK.child_link
#print axioms BFormation.DustK.child_link
#check @BFormation.DustK.good_tab
#print axioms BFormation.DustK.good_tab
#check @BFormation.DustK.copy_cover
#print axioms BFormation.DustK.copy_cover
#check @BFormation.DustK.copy_closed
#print axioms BFormation.DustK.copy_closed
#check @BFormation.DustK.inv_all
#print axioms BFormation.DustK.inv_all
#check @BFormation.DustK.dust
#print axioms BFormation.DustK.dust
#check @BFormation.DustK.w_tsum
#print axioms BFormation.DustK.w_tsum
#check @BFormation.DustK.tail_bound
#print axioms BFormation.DustK.tail_bound
#check @BFormation.DustK.meet_iff_link
#print axioms BFormation.DustK.meet_iff_link
#check @BFormation.DustK.group_width
#print axioms BFormation.DustK.group_width
#check @BFormation.DustK.piece_box
#print axioms BFormation.DustK.piece_box
#check @BFormation.DustK.piece_compact
#print axioms BFormation.DustK.piece_compact
#check @BFormation.DustK.piece_closed
#print axioms BFormation.DustK.piece_closed
#check @BFormation.DustK.piece_meet
#print axioms BFormation.DustK.piece_meet
#check @BFormation.DustK.group_close
#print axioms BFormation.DustK.group_close
#check @BFormation.DustK.bset_cover
#print axioms BFormation.DustK.bset_cover
#check @BFormation.DustK.connected_close
#print axioms BFormation.DustK.connected_close
#check @BFormation.DustK.connected_point
#print axioms BFormation.DustK.connected_point
#check @BFormation.DustK.bset_totally_disconnected
#print axioms BFormation.DustK.bset_totally_disconnected
#check @BFormation.Table.mask_count
#print axioms BFormation.Table.mask_count
#check @BFormation.Table.F4_same_degrees_A1
#print axioms BFormation.Table.F4_same_degrees_A1
#check @BFormation.Table.F4_shift_count_A1
#print axioms BFormation.Table.F4_shift_count_A1
#check @BFormation.Table.F4_shift_opposite_A1
#print axioms BFormation.Table.F4_shift_opposite_A1
#check @BFormation.Table.F4_same_degrees_A2
#print axioms BFormation.Table.F4_same_degrees_A2
#check @BFormation.Table.F4_shift_count_A2
#print axioms BFormation.Table.F4_shift_count_A2
#check @BFormation.Table.F4_shift_opposite_A2
#print axioms BFormation.Table.F4_shift_opposite_A2
#check @BFormation.Table.F4_same_degrees_A3
#print axioms BFormation.Table.F4_same_degrees_A3
#check @BFormation.Table.F4_shift_count_A3
#print axioms BFormation.Table.F4_shift_count_A3
#check @BFormation.Table.F4_shift_opposite_A3
#print axioms BFormation.Table.F4_shift_opposite_A3
#check @BFormation.Table.F4_same_degrees_A4
#print axioms BFormation.Table.F4_same_degrees_A4
#check @BFormation.Table.F4_shift_count_A4
#print axioms BFormation.Table.F4_shift_count_A4
#check @BFormation.Table.F4_shift_opposite_A4
#print axioms BFormation.Table.F4_shift_opposite_A4
#check @BFormation.Table.F5_A1_A2
#print axioms BFormation.Table.F5_A1_A2
#check @BFormation.Table.F5_A1_A3
#print axioms BFormation.Table.F5_A1_A3
#check @BFormation.Table.F5_A1_A4
#print axioms BFormation.Table.F5_A1_A4
#check @BFormation.Table.F5_A2_A3
#print axioms BFormation.Table.F5_A2_A3
#check @BFormation.Table.F5_A2_A4
#print axioms BFormation.Table.F5_A2_A4
#check @BFormation.Table.F5_A3_A4
#print axioms BFormation.Table.F5_A3_A4
#check @BFormation.DustK.meet_tails
#print axioms BFormation.DustK.meet_tails
#check @BFormation.DustK.meet_tails_count
#print axioms BFormation.DustK.meet_tails_count
#check @BFormation.DustK.meet_tails_loop
#print axioms BFormation.DustK.meet_tails_loop
#check @BFormation.DustK.wide_bound_fails
#print axioms BFormation.DustK.wide_bound_fails
#check @BFormation.DustK.meet_colour
#print axioms BFormation.DustK.meet_colour
#check @BFormation.DustK.meet_walk_ge_three
#print axioms BFormation.DustK.meet_walk_ge_three
#check @BFormation.Carry.B3.counts
#print axioms BFormation.Carry.B3.counts
#check @BFormation.Carry.B3.recurrence
#print axioms BFormation.Carry.B3.recurrence
#check @BFormation.Carry.B4.counts
#print axioms BFormation.Carry.B4.counts
#check @BFormation.Carry.B4.recurrence
#print axioms BFormation.Carry.B4.recurrence
#check @BFormation.Cover.wsum_add_mem
#print axioms BFormation.Cover.wsum_add_mem
#check @BFormation.Cover.attractor_isCompact
#print axioms BFormation.Cover.attractor_isCompact
#check @BFormation.Cover.subset_attractor_of_cover
#print axioms BFormation.Cover.subset_attractor_of_cover

import PrimeGaps07998

/-! The first output is the full target and the exact antecedents of the
reduction. Dependencies on ordinary hypotheses never appear as axioms. -/

open PrimeGaps

#print PrimeGaps.GapTheorem
#check PrimeGaps.reduction
#print PrimeGaps.CrossInput
#print PrimeGaps.Approximation
#print PrimeGaps.Insertion
#print PrimeGaps.Residual
#print PrimeGaps.OuterBound
#check PrimeGaps.Fourier.round_witness
#print axioms PrimeGaps.Fourier.round_witness
#print axioms PrimeGaps.Fourier.envelope_dominates
#print axioms PrimeGaps.Fourier.envelope_mass
#print axioms PrimeGaps.Fourier.auto_mass
#check PrimeGaps.Fourier.majorant_exists
#print axioms PrimeGaps.Fourier.majorant_exists
#check PrimeGaps.smooth_reduction
#print axioms PrimeGaps.smooth_reduction
#print PrimeGaps.WitnessBounds
#print axioms PrimeGaps.Lines.Line.determinant_count
#print axioms PrimeGaps.Fourier.amplitude_nodes
#print axioms PrimeGaps.Fourier.curvature_nodes
#print axioms PrimeGaps.Fourier.witness_denom
#print axioms PrimeGaps.Fourier.witness_bounds
#print axioms PrimeGaps.Fourier.box_parseval
#print axioms PrimeGaps.Fourier.integrable_polygon_transform
#check PrimeGaps.Fourier.norm_witness
#print axioms PrimeGaps.Fourier.norm_witness
#print axioms PrimeGaps.Quad.integral_sample
#print axioms PrimeGaps.Fourier.interpolation_charge
#print PrimeGaps.Fourier.SampleBound
#print axioms PrimeGaps.Fourier.SampleBound.bounds
#print axioms PrimeGaps.Fourier.Cert.rotations
#print axioms PrimeGaps.Fourier.Cert.cells
#print axioms PrimeGaps.Fourier.Cert.full_charge
#print axioms PrimeGaps.Fourier.Cert.cell_error
#check PrimeGaps.Fourier.norm_certified
#print axioms PrimeGaps.Fourier.norm_certified
#check PrimeGaps.Fourier.certified_witness
#print axioms PrimeGaps.Fourier.certified_witness
#print axioms PrimeGaps.unscaled_bounds
#print axioms PrimeGaps.remainder_tight
#print axioms PrimeGaps.delta_bounds
#print axioms PrimeGaps.Radical.fiber_bound
#print axioms PrimeGaps.Radical.product_series
#print axioms PrimeGaps.Radical.Z_bound
#print axioms PrimeGaps.sieve_harm_bound
#print axioms PrimeGaps.physical_residual
#print axioms PrimeGaps.coeff_le_two
#print PrimeGaps.Pair.main
#check PrimeGaps.Pair.A
#print axioms PrimeGaps.Pair.mask_difference
#print axioms PrimeGaps.Pair.center_error
#print axioms PrimeGaps.Pair.center_decomposition
#print axioms PrimeGaps.Pair.A
#check PrimeGaps.Pair.whole_cost
#print axioms PrimeGaps.Pair.whole_cost
#print axioms PrimeGaps.Pair.AA
#print axioms PrimeGaps.Pair.AW
#print axioms PrimeGaps.Pair.WW
#print PrimeGaps.MovingInput
#print axioms PrimeGaps.MovingInput.toCross
#check PrimeGaps.Pair.B
#print axioms PrimeGaps.Pair.B
#print axioms PrimeGaps.Pair.AV
#print axioms PrimeGaps.Pair.AE
#print axioms PrimeGaps.Pair.VW
#print axioms PrimeGaps.Pair.EW
#print PrimeGaps.InteriorInput
#print axioms PrimeGaps.InteriorInput.toMoving
#print axioms PrimeGaps.Mesh.Grid.cost_upper
#print axioms PrimeGaps.Mesh.T_VV
#print axioms PrimeGaps.Mesh.T_VE
#print axioms PrimeGaps.Mesh.T_EV
#print axioms PrimeGaps.Mesh.T_EE
#check PrimeGaps.cross
#print axioms PrimeGaps.cross
#check PrimeGaps.arithmetic_cost
#print axioms PrimeGaps.arithmetic_cost
#print axioms PrimeGaps.Truncated.seven
#print axioms PrimeGaps.Grouping.high
#print axioms PrimeGaps.Grouping.low
#print axioms PrimeGaps.Grouping.Before.after
#print axioms PrimeGaps.Grouping.Range.all_costs
#print axioms PrimeGaps.shell_mass
#print axioms PrimeGaps.unit_row
#print axioms PrimeGaps.Table.bound
#print axioms PrimeGaps.CrossInput.lim_bound
#print axioms PrimeGaps.RealWeil.trace_estimate
#print axioms PrimeGaps.reduction
#print axioms PrimeGaps.total_harm
#print axioms PrimeGaps.gamma_control
#print axioms PrimeGaps.arch_split_bound
#print axioms PrimeGaps.pole_trace_bound
#check PrimeGaps.residual_of_gamma
#print axioms PrimeGaps.residual_of_gamma
#print axioms PrimeGaps.PositiveSide.resolvent
#print axioms PrimeGaps.PositiveSide.angular_series
#print axioms PrimeGaps.PositiveSide.tail_sum
#print axioms PrimeGaps.PositiveSide.formula
#print axioms PrimeGaps.PositiveSide.tail_bound
#print axioms PrimeGaps.PositiveSide.amp_energy
#print axioms PrimeGaps.PositiveSide.physical_error
#print axioms PrimeGaps.window_above
#print axioms PrimeGaps.uniform_errors
#print axioms PrimeGaps.real_insertion
#print axioms PrimeGaps.window_main
#print axioms PrimeGaps.Wings.high_small
#print axioms PrimeGaps.Wings.empty_core
#print axioms PrimeGaps.Wings.sliding_bound
#print axioms PrimeGaps.Wings.outer_prime
#print axioms PrimeGaps.Wings.short_iff
#print axioms PrimeGaps.outer_of_boxes
#print PrimeGaps.PhysicalInsertion
#print PrimeGaps.Wings.ShortPrimes
#check PrimeGaps.physical_reduction
#print axioms PrimeGaps.physical_reduction
#print PrimeGaps.Sharp.ShortPairs
#print axioms PrimeGaps.Sharp.rest_span
#print axioms PrimeGaps.Sharp.extended_interval
#print axioms PrimeGaps.Sharp.signed_eq
#print axioms PrimeGaps.Sharp.summation
#print axioms PrimeGaps.Sharp.physical_of_short
#print PrimeGaps.Sharp.SignedFloors
#print axioms PrimeGaps.Sharp.cut_identity
#print axioms PrimeGaps.Sharp.corner_le
#print axioms PrimeGaps.Sharp.sum_psi_diff
#print axioms PrimeGaps.Sharp.reindex_form
#print axioms PrimeGaps.Sharp.finite_error
#print axioms PrimeGaps.Sharp.short_of_floors
#print axioms PrimeGaps.Osc.kusmin
#print axioms PrimeGaps.Osc.derivative_second
#print axioms PrimeGaps.Osc.reciprocal_first
#print axioms PrimeGaps.Osc.reciprocal_second
#print axioms PrimeGaps.Osc.shift_corr
#print axioms PrimeGaps.Osc.van_der_corput
#print axioms PrimeGaps.Osc.derivative_third
#print axioms PrimeGaps.Osc.closed_third_signed
#print axioms PrimeGaps.Lines.Line.Region.full
#print axioms PrimeGaps.Lines.Line.short_segment
#print axioms PrimeGaps.Osc.weighted_bound
#print axioms PrimeGaps.Osc.mass_mul
#check PrimeGaps.Lines.Line.weighted_short_segment
#print axioms PrimeGaps.Lines.Line.weighted_short_segment
#print axioms PrimeGaps.Ratios.red_card
#print axioms PrimeGaps.Ratios.positive_count
#print axioms PrimeGaps.Ratios.positive_inverse
#print axioms PrimeGaps.Ratios.Box.gcd_mass
#print axioms PrimeGaps.Ratios.Box.raw_bound
#print axioms PrimeGaps.Ratios.Box.paired_normalized
#check PrimeGaps.Ratios.bilinear
#print axioms PrimeGaps.Ratios.bilinear
#print axioms PrimeGaps.Fejer.major
#print axioms PrimeGaps.Fejer.paired_error
#print axioms PrimeGaps.Fejer.sum_charge
#print axioms PrimeGaps.Fejer.product_charge
#print axioms PrimeGaps.Fejer.signal_band
#print axioms PrimeGaps.Fejer.joint
#print axioms PrimeGaps.Fejer.complex_total
#print axioms PrimeGaps.SmallDiv.divisor_le
#check PrimeGaps.Fejer.bilinear_floor
#print axioms PrimeGaps.Fejer.bilinear_floor
#print axioms PrimeGaps.Fejer.cut_cost
#print axioms PrimeGaps.Fejer.uniform_block
#check PrimeGaps.Fejer.uniform_rectangle
#print axioms PrimeGaps.Fejer.uniform_rectangle
#print axioms PrimeGaps.Fejer.outer_rectangle
#print axioms PrimeGaps.Fejer.coprime_exact
#print axioms PrimeGaps.Fejer.Ends.divide
#check PrimeGaps.Fejer.outer_coprime
#print axioms PrimeGaps.Fejer.outer_coprime
#print axioms PrimeGaps.Upper.controls_square
#print axioms PrimeGaps.Upper.price_small
#check PrimeGaps.Upper.short
#print axioms PrimeGaps.Upper.short
#print axioms PrimeGaps.Sharp.atom_limit
#print axioms PrimeGaps.Sharp.short_bound
#print axioms PrimeGaps.Sharp.pack_error
#print axioms PrimeGaps.Sharp.strip_exact
#check PrimeGaps.Sharp.strip_bound
#print axioms PrimeGaps.Sharp.strip_bound
#print axioms PrimeGaps.Sharp.tail_error
#check PrimeGaps.Sharp.tail_iff_short
#print axioms PrimeGaps.Sharp.tail_iff_short
#print axioms PrimeGaps.Fejer.free_psi
#print axioms PrimeGaps.Fejer.psi_range
#print axioms PrimeGaps.Sharp.free_inner
#print axioms PrimeGaps.Sharp.free_log
#print axioms PrimeGaps.Sharp.free_completion
#print axioms PrimeGaps.Sharp.packed_exact
#print axioms PrimeGaps.Sharp.row_exact
#print axioms PrimeGaps.Sharp.tail_rows
#print axioms PrimeGaps.Sharp.free_gates
#print axioms PrimeGaps.Sharp.actual_cube
#print axioms PrimeGaps.Sharp.log_total
#print axioms PrimeGaps.Sharp.cut_total
#check PrimeGaps.Sharp.double_bound
#print axioms PrimeGaps.Sharp.double_bound
#print axioms PrimeGaps.Sharp.double_small
#check PrimeGaps.Sharp.unit_iff_short
#print axioms PrimeGaps.Sharp.unit_iff_short
#print axioms PrimeGaps.Height.stairs_lower
#print axioms PrimeGaps.Height.moment
#print axioms PrimeGaps.Height.damp_lower
#print axioms PrimeGaps.Height.damp_upper
#print axioms PrimeGaps.Height.total_bound
#print axioms PrimeGaps.Height.decay_level
#print axioms PrimeGaps.Height.Z_lower
#check PrimeGaps.Height.mertens_upper
#print axioms PrimeGaps.Height.mertens_upper
#check PrimeGaps.Height.log_le_level
#print axioms PrimeGaps.Height.log_le_level
#print axioms PrimeGaps.Envelope.power_lower
#print axioms PrimeGaps.Envelope.glue
#print axioms PrimeGaps.Envelope.sB2_bound
#print axioms PrimeGaps.Envelope.sB3_bound
#print axioms PrimeGaps.Envelope.sA3_bound
#print axioms PrimeGaps.Envelope.sA4_bound
#print axioms PrimeGaps.Envelope.sB4_bound
#print axioms PrimeGaps.Envelope.A4_tail
#print axioms PrimeGaps.Envelope.B4_tail
#print axioms PrimeGaps.Envelope.T_step
#print axioms PrimeGaps.Envelope.T_tail
#check PrimeGaps.Envelope.A_step
#print axioms PrimeGaps.Envelope.A_step
#check PrimeGaps.Envelope.B_step
#print axioms PrimeGaps.Envelope.B_step
#print axioms PrimeGaps.Rosser.good_add
#print axioms PrimeGaps.Rosser.coeff_add
#print axioms PrimeGaps.Rosser.mass_add
#check PrimeGaps.Rosser.bracket
#print axioms PrimeGaps.Rosser.bracket
#print axioms PrimeGaps.Rosser.mesh_child
#print axioms PrimeGaps.Rosser.transfer
#print axioms PrimeGaps.Rosser.bounds
#print axioms PrimeGaps.Rosser.upper_density
#check PrimeGaps.Rosser.terminal
#print axioms PrimeGaps.Rosser.terminal
#print axioms PrimeGaps.Rosser.evaluate
#check PrimeGaps.Rosser.window
#print axioms PrimeGaps.Rosser.window
#print axioms PrimeGaps.Masks.Bound.diagonal
#print axioms PrimeGaps.Masks.Bound.binary
#print axioms PrimeGaps.Masks.Bound.compare
#check PrimeGaps.Masks.Thin.bound
#print axioms PrimeGaps.Masks.Thin.bound
#print axioms PrimeGaps.Masks.Thin.allLeft
#print axioms PrimeGaps.Masks.Thin.allRight
#print axioms PrimeGaps.Rosser.prefix_bound
#print axioms PrimeGaps.Rosser.level_good
#print axioms PrimeGaps.Rosser.exists_active
#print axioms PrimeGaps.Rosser.active_unique
#check PrimeGaps.Rosser.Active.budget
#print axioms PrimeGaps.Rosser.Active.budget
#print axioms PrimeGaps.Rosser.large_count
#print axioms PrimeGaps.Rosser.Active.tiny_right
#print axioms PrimeGaps.Rosser.Active.checks_iff
#print axioms PrimeGaps.Rosser.thin_active
#print axioms PrimeGaps.Rosser.thin_tight
#print axioms PrimeGaps.Rosser.formula
#print axioms PrimeGaps.Rosser.sum_bijection
#print axioms PrimeGaps.Rosser.error_exact
#check PrimeGaps.Rosser.transfer_price
#print axioms PrimeGaps.Rosser.transfer_price
#print axioms PrimeGaps.Rosser.lift_exact
#print axioms PrimeGaps.Rosser.base_bound
#check PrimeGaps.Rosser.error_small
#print axioms PrimeGaps.Rosser.error_small
#print axioms PrimeGaps.Rosser.on_square
#check PrimeGaps.Rosser.short
#print axioms PrimeGaps.Rosser.short
#print axioms PrimeGaps.Saddle.Scale.gauss_bound
#print axioms PrimeGaps.Saddle.Centre.defect
#print axioms PrimeGaps.Saddle.Centre.tile_error
#print axioms PrimeGaps.Saddle.Centre.near_bound
#print axioms PrimeGaps.Saddle.full_small
#print axioms PrimeGaps.Saddle.Centre.correct
#print axioms PrimeGaps.Saddle.arc_bound
#check PrimeGaps.Saddle.formula
#print axioms PrimeGaps.Saddle.formula
#print axioms PrimeGaps.Saddle.amplitude_relative
#print axioms PrimeGaps.Strips.Data.direction
#print axioms PrimeGaps.Strips.Direction.count
#print axioms PrimeGaps.Strips.Direction.fiber_sum
#print axioms PrimeGaps.Strips.Direction.combine
#check PrimeGaps.Strips.law
#print axioms PrimeGaps.Strips.law
#print axioms PrimeGaps.Strips.Law.strip_sum
#check PrimeGaps.Strips.Batch.saving
#print axioms PrimeGaps.Strips.Batch.saving
#print axioms PrimeGaps.Strips.Tower.positive
#check PrimeGaps.Strips.Tower.all_terms
#print axioms PrimeGaps.Strips.Tower.all_terms
#print axioms PrimeGaps.Free.tower_ok
#print axioms PrimeGaps.Free.high
#print axioms PrimeGaps.Free.low
#print axioms PrimeGaps.Free.band
#print axioms PrimeGaps.Free.signal_charge
#check PrimeGaps.Free.plain_floor
#print axioms PrimeGaps.Free.plain_floor
#print axioms PrimeGaps.Strips.assemble
#check PrimeGaps.Strips.Tower.rectangle
#print axioms PrimeGaps.Strips.Tower.rectangle
#print axioms PrimeGaps.HB.Level.actual
#check PrimeGaps.HB.Level.total
#print axioms PrimeGaps.HB.Level.total
#print axioms PrimeGaps.HB.Ample.collect_pair
#print axioms PrimeGaps.HB.edge_charge
#print axioms PrimeGaps.HB.freeze_price
#print axioms PrimeGaps.HB.coarse_eq
#check PrimeGaps.HB.coarse_price
#print axioms PrimeGaps.HB.coarse_price
#print axioms PrimeGaps.HB.weighted
#print axioms PrimeGaps.HB.open_coordinate
#print axioms PrimeGaps.HB.free_total
#print axioms PrimeGaps.HB.gate_bound
#print axioms PrimeGaps.HB.on_labels
#print axioms PrimeGaps.HB.split_total
#print axioms PrimeGaps.HB.Shape.high
#print axioms PrimeGaps.HB.Lengths.route
#print axioms PrimeGaps.HB.Lengths.tiny
#print axioms PrimeGaps.HB.Lengths.routed
#check PrimeGaps.HB.frame_total
#print axioms PrimeGaps.HB.frame_total
#print axioms PrimeGaps.HB.level_interval
#print axioms PrimeGaps.HB.mesh_bound
#print axioms PrimeGaps.HB.Profile.sizes
#print axioms PrimeGaps.HB.total_boxes
#check PrimeGaps.HB.tuple_total
#print axioms PrimeGaps.HB.tuple_total
#print axioms PrimeGaps.HB.convolve
#print axioms PrimeGaps.HB.adjoin_sum
#print axioms PrimeGaps.HB.Single.prepend
#print axioms PrimeGaps.HB.mu_letter
#print axioms PrimeGaps.HB.accounts.step
#check PrimeGaps.HB.accounts.seven
#print axioms PrimeGaps.HB.accounts.seven
#print axioms PrimeGaps.HB.accounts.mangoldt
#print axioms PrimeGaps.HB.prod_chosen
#print axioms PrimeGaps.HB.Tags.profile
#print axioms PrimeGaps.HB.view_word
#print axioms PrimeGaps.HB.view_mangoldt
#check PrimeGaps.HB.Tags.actual
#print axioms PrimeGaps.HB.Tags.actual
#print axioms PrimeGaps.HB.Tags.bound
#check PrimeGaps.HB.old_tag
#print axioms PrimeGaps.HB.old_tag
#check PrimeGaps.HB.wide_tag
#print axioms PrimeGaps.HB.wide_tag
#check PrimeGaps.HB.First.unique
#print axioms PrimeGaps.HB.First.unique
#check PrimeGaps.HB.first_exists
#print axioms PrimeGaps.HB.first_exists
#print axioms PrimeGaps.HB.First.left
#print axioms PrimeGaps.HB.First.right
#print axioms PrimeGaps.HB.pick_weight
#print axioms PrimeGaps.HB.weight_le
#print axioms PrimeGaps.HB.lam_shell
#print axioms PrimeGaps.HB.unit_shell
#print axioms PrimeGaps.HB.active_eq
#print axioms PrimeGaps.HB.block_tags
#print axioms PrimeGaps.HB.trim_block
#print axioms PrimeGaps.HB.dyad_bound
#print axioms PrimeGaps.HB.shell_tag
#check PrimeGaps.HB.all_tags
#print axioms PrimeGaps.HB.all_tags
#print axioms PrimeGaps.HB.bill_bound
#print axioms PrimeGaps.HB.bill_small
#check PrimeGaps.HB.unitFloors
#print axioms PrimeGaps.HB.unitFloors
#check PrimeGaps.HB.shortPairs
#print axioms PrimeGaps.HB.shortPairs

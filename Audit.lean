import Ordered

-- Audit all public theorem declarations and the principal equivalences.

-- Ballot
#print axioms Ordered.step_counts
#print axioms Ordered.Fits.length
#print axioms Ordered.ballot_mem
#print axioms Ordered.ballot_card
#print axioms Ordered.ballotEquiv
#print axioms Ordered.ballot_count
#print axioms Ordered.ballot_nonempty
#print axioms Ordered.triangle_spectrum

-- Bijection
#print axioms Ordered.realize
#print axioms Ordered.decode
#print axioms Ordered.dyck_fits
#print axioms Ordered.encode_length
#print axioms Ordered.encode_unique
#print axioms Ordered.encode_onto
#print axioms Ordered.dyckEquiv
#print axioms Ordered.family_length
#print axioms Ordered.allEquiv

-- Catalan
#print axioms Ordered.play_count
#print axioms Ordered.play_count_binomial
#print axioms Ordered.P
#print axioms Ordered.length_polynomial
#print axioms Ordered.catalan_pos
#print axioms Ordered.odd_spectrum
#print axioms Ordered.sharp
#print axioms Ordered.holes_initial
#print axioms Ordered.holes_count

-- Conventions
#print axioms Ordered.indices_surj
#print axioms Ordered.indices_inj
#print axioms Ordered.indices_positive
#print axioms Ordered.Rule.indices_rule
#print axioms Ordered.paper_rule_back
#print axioms Ordered.Move.toPaper
#print axioms Ordered.paper_move_back
#print axioms Ordered.move_iff_paper

-- Game
#print axioms Ordered.F_zero
#print axioms Ordered.F_one
#print axioms Ordered.F_add
#print axioms Ordered.F_pos
#print axioms Ordered.F_mono
#print axioms Ordered.Rule.unique
#print axioms Ordered.Rule.eligible
#print axioms Ordered.Move.unique
#print axioms Ordered.Move.left
#print axioms Ordered.Move.right
#print axioms Ordered.Walk.single
#print axioms Ordered.Walk.append
#print axioms Ordered.Walk.unique
#print axioms Ordered.Walk.left
#print axioms Ordered.Walk.right
#print axioms Ordered.value_append
#print axioms Ordered.phi_append
#print axioms Ordered.F_split
#print axioms Ordered.Rule.stats
#print axioms Ordered.Move.stats
#print axioms Ordered.Move.decrease
#print axioms Ordered.termination
#print axioms Ordered.Walk.stats
#print axioms Ordered.completion
#print axioms Ordered.spectrum_nonempty
#print axioms Ordered.spectrum_finite

-- Interval
#print axioms Ordered.length_ones
#print axioms Ordered.value_ones
#print axioms Ordered.ones_add
#print axioms Ordered.merges_iff
#print axioms Ordered.Merges.walk
#print axioms Ordered.Build.append
#print axioms Ordered.Build.finish
#print axioms Ordered.build_single
#print axioms Ordered.build_all
#print axioms Ordered.suffix_fill
#print axioms Ordered.terminal_gap
#print axioms Ordered.terminal_chain
#print axioms Ordered.normal_form
#print axioms Ordered.terminal_length
#print axioms Ordered.standard_lower
#print axioms Ordered.standard_fill
#print axioms Ordered.standard_interval

-- Local
#print axioms Ordered.Rule.lower
#print axioms Ordered.Close.refl
#print axioms Ordered.Close.one
#print axioms Ordered.Close.pair
#print axioms Ordered.Close.two_one
#print axioms Ordered.Close.both
#print axioms Ordered.Close.symm
#print axioms Ordered.Close.cons
#print axioms Ordered.Close.append
#print axioms Ordered.Detour.walk
#print axioms Ordered.Detour.append
#print axioms Ordered.Detour.join
#print axioms Ordered.critical
#print axioms Ordered.refined_join
#print axioms Ordered.local_join

-- OneMerge
#print axioms Ordered.Detour.size
#print axioms Ordered.Detour.recover
#print axioms Ordered.Detour.right
#print axioms Ordered.Terminal.sorted
#print axioms Ordered.Detour.thin
#print axioms Ordered.anchor_exists
#print axioms Ordered.Anchor.unique
#print axioms Ordered.one_merge_bound
#print axioms Ordered.no_merge_interval
#print axioms Ordered.tab_length
#print axioms Ordered.equality_family

-- Paths
#print axioms Ordered.code_length
#print axioms Ordered.fits_nil
#print axioms Ordered.fits_up
#print axioms Ordered.fits_down
#print axioms Ordered.fits_root
#print axioms Ordered.code_injective

-- Priority
#print axioms Ordered.Before.none
#print axioms Ordered.Prefer.move
#print axioms Ordered.Prefer.decrease
#print axioms Ordered.Switch.prefer
#print axioms Ordered.Prefer.switch
#print axioms Ordered.Run.single
#print axioms Ordered.Run.append
#print axioms Ordered.prefer_join
#print axioms Ordered.stabilize
#print axioms Ordered.stable_length
#print axioms Ordered.run_length

-- Rigid
#print axioms Ordered.Rigid.run
#print axioms Ordered.rigid_unique

-- Spectrum
#print axioms Ordered.Complete.prepend
#print axioms Ordered.Complete.cons
#print axioms Ordered.Complete.mem
#print axioms Ordered.Change.valid
#print axioms Ordered.Chain.cons
#print axioms Ordered.coherence
#print axioms Ordered.connected
#print axioms Ordered.Chain.barrier
#print axioms Ordered.gaps

-- Thin
#print axioms Ordered.Move.le
#print axioms Ordered.Walk.le
#print axioms Ordered.Z_le
#print axioms Ordered.Thin.follow
#print axioms Ordered.Thin.step
#print axioms Ordered.Thin.bound
#print axioms Ordered.Thin.tail
#print axioms Ordered.Thin.no_rise
#print axioms Ordered.Thin.no_fall
#print axioms Ordered.Switch.move
#print axioms Ordered.Switch.len
#print axioms Ordered.Sorted.tail
#print axioms Ordered.Sorted.head_le
#print axioms Ordered.Sorted.first
#print axioms Ordered.Push.next
#print axioms Ordered.Push.pair
#print axioms Ordered.Push.braid
#print axioms Ordered.Push.braid'
#print axioms Ordered.push_switch
#print axioms Ordered.Rigid.suffix
#print axioms Ordered.Rigid.drop
#print axioms Ordered.Rigid.replace_head
#print axioms Ordered.Rigid.force

-- Triangle
#print axioms Ordered.tab_congr
#print axioms Ordered.tab_get
#print axioms Ordered.tab_index
#print axioms Ordered.tab_pair
#print axioms Ordered.tab_merge
#print axioms Ordered.start
#print axioms Ordered.state_injective
#print axioms Ordered.finish_terminal
#print axioms Ordered.up_move
#print axioms Ordered.down_move
#print axioms Ordered.final_move
#print axioms Ordered.state_moves
#print axioms Ordered.state_live
#print axioms Ordered.state_reachable
#print axioms Ordered.state_closed
#print axioms Ordered.component

-- Upstream
#print axioms Ordered.Upstream.contextual
#print axioms Ordered.Upstream.of_step
#print axioms Ordered.Upstream.to_step
#print axioms Ordered.Upstream.step_iff

-- Witness
#print axioms Ordered.Walk.shift
#print axioms Ordered.Move.shift
#print axioms Ordered.separate
#print axioms Ordered.last_fork
#print axioms Ordered.hole_witness
#print axioms Ordered.Witness.neighbors

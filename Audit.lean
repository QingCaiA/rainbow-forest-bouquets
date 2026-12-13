import Rainbow
import Lean
open Lean
set_option pp.funBinderTypes true
#print Rainbow.pairs
#print Rainbow.mass
#print Rainbow.Matches
#print Rainbow.Graph.Copy
#print Rainbow.Graph.Universal
#print Rainbow.Graph.Covers
#print Rainbow.Graph.Circuit
#print Rainbow.Graph.HasCycle
#print Rainbow.scale
#print Rainbow.ChainRate.rate
#print Rainbow.ForestOver
#print Rainbow.Bouquets
#print Rainbow.Cyclic
#print Rainbow.Crown.DegTwo
#print Rainbow.Crown.Top
#print Rainbow.Crown.Sharp
#print Rainbow.Crown.LowerScale
#print Rainbow.Crown.Family
#print Rainbow.Crown.Orchards
#print Rainbow.Crown.OpenAt
#print Rainbow.Crown.Test
#print Rainbow.Crown.Quiet
#print Rainbow.Crown.Apart
#print Rainbow.Crown.copies
#print Rainbow.Crown.repeatSet
#print Rainbow.Corridor.Screen
#print Rainbow.Crown.Eight.graph
#print Rainbow.Crown.Eight.e3
#print Rainbow.Crown.Eight.e2
#print Rainbow.Crown.Eight.e1
#print Rainbow.Crown.Eight.e0
#print Rainbow.Crown.Eight.tri
#print Rainbow.Caps
#print Rainbow.FinishAt
#print Rainbow.Crown.Tiers
#print Rainbow.Crown.Tiny
#print Rainbow.Crown.Layout
#print Rainbow.Crown.UniqueEdge
#print Rainbow.Crown.Ordered
#print Rainbow.Crown.Ready
#print Rainbow.Crown.price
#print Rainbow.Crown.cost
#check Rainbow.Crown.root_choice
#print axioms Rainbow.Crown.root_choice
#check Rainbow.any_budget
#print axioms Rainbow.any_budget
#check Rainbow.Crown.attach
#print axioms Rainbow.Crown.attach
#check Rainbow.Crown.blocked
#print axioms Rainbow.Crown.blocked
#check Rainbow.Crown.opposite
#print axioms Rainbow.Crown.opposite
#check Rainbow.Crown.shrink
#print axioms Rainbow.Crown.shrink
#check Rainbow.Crown.compare
#print axioms Rainbow.Crown.compare
#check Rainbow.Layer.bands
#print axioms Rainbow.Layer.bands
#check Rainbow.choose_block
#print axioms Rainbow.choose_block
#check Rainbow.Corridor.pullback
#print axioms Rainbow.Corridor.pullback
#check Rainbow.Corridor.uniform
#print axioms Rainbow.Corridor.uniform
#check Rainbow.Corridor.Tri.hit
#print axioms Rainbow.Corridor.Tri.hit
#check Rainbow.Corridor.obstruct
#print axioms Rainbow.Corridor.obstruct
#check Rainbow.Crown.extend_cycle
#print axioms Rainbow.Crown.extend_cycle
#check Rainbow.Crown.positive
#print axioms Rainbow.Crown.positive
#check Rainbow.Crown.accept
#print axioms Rainbow.Crown.accept
#check Rainbow.Crown.top_of_sharp
#print axioms Rainbow.Crown.top_of_sharp
#check Rainbow.Crown.classification
#print axioms Rainbow.Crown.classification
#check Rainbow.Bouquets.mono
#print axioms Rainbow.Bouquets.mono
#check Rainbow.petal_card
#print axioms Rainbow.petal_card
#check Rainbow.Bouquets.info
#print axioms Rainbow.Bouquets.info
#check Rainbow.Bouquets.cyclic
#print axioms Rainbow.Bouquets.cyclic
#check Rainbow.Bouquets.oriented
#print axioms Rainbow.Bouquets.oriented
#check Rainbow.glue_injection
#print axioms Rainbow.glue_injection
#check Rainbow.glue_maps
#print axioms Rainbow.glue_maps
#check Rainbow.extend_petal
#print axioms Rainbow.extend_petal
#check Rainbow.Bouquets.extend
#print axioms Rainbow.Bouquets.extend
#check Rainbow.place_bouquets
#print axioms Rainbow.place_bouquets
#check Rainbow.two_petals
#print axioms Rainbow.two_petals
#check Rainbow.separated_petals
#print axioms Rainbow.separated_petals
#check Rainbow.bridged_rings
#print axioms Rainbow.bridged_rings
#check Rainbow.scale_large
#print axioms Rainbow.scale_large
#check Rainbow.budget_of_divisors
#print axioms Rainbow.budget_of_divisors
#check Rainbow.eventual_strong
#print axioms Rainbow.eventual_strong
#check Rainbow.eventual_budget
#print axioms Rainbow.eventual_budget
#check Rainbow.square_budget
#print axioms Rainbow.square_budget
#check Rainbow.Crown.necessary_realization
#print axioms Rainbow.Crown.necessary_realization
#check Rainbow.Crown.reject
#print axioms Rainbow.Crown.reject
#check Rainbow.Crown.small
#print axioms Rainbow.Crown.small
#check Rainbow.Crown.exclusive
#print axioms Rainbow.Crown.exclusive
#check Rainbow.Crown.necessary
#print axioms Rainbow.Crown.necessary
#check Rainbow.bridge_bad
#print axioms Rainbow.bridge_bad
#check Rainbow.Crown.rep
#print axioms Rainbow.Crown.rep
#check Rainbow.Crown.lift_cut
#print axioms Rainbow.Crown.lift_cut
#check Rainbow.Crown.repeat_screen
#print axioms Rainbow.Crown.repeat_screen
#check Rainbow.Crown.back
#print axioms Rainbow.Crown.back
#check Rainbow.Crown.repeated
#print axioms Rainbow.Crown.repeated
#check Rainbow.mem_pairs
#print axioms Rainbow.mem_pairs
#check Rainbow.mem_nbr
#print axioms Rainbow.mem_nbr
#check Rainbow.mass_mono
#print axioms Rainbow.mass_mono
#check Rainbow.Caps.sub
#print axioms Rainbow.Caps.sub
#check Rainbow.mass_sum
#print axioms Rainbow.mass_sum
#check Rainbow.mass_le
#print axioms Rainbow.mass_le
#check Rainbow.mass_bound
#print axioms Rainbow.mass_bound
#check Rainbow.mass_rows
#print axioms Rainbow.mass_rows
#check Rainbow.across
#print axioms Rainbow.across
#check Rainbow.degree_bound
#print axioms Rainbow.degree_bound
#check Rainbow.mass_drop
#print axioms Rainbow.mass_drop
#check Rainbow.remove_loss
#print axioms Rainbow.remove_loss
#check Rainbow.Crown.record
#print axioms Rainbow.Crown.record
#check Rainbow.Crown.compile_test
#print axioms Rainbow.Crown.compile_test
#check Rainbow.Layer.cross_square
#print axioms Rainbow.Layer.cross_square
#check Rainbow.Crown.ring_bound
#print axioms Rainbow.Crown.ring_bound
#check Rainbow.Crown.thin_soil
#print axioms Rainbow.Crown.thin_soil
#check Rainbow.Crown.thin_forest
#print axioms Rainbow.Crown.thin_forest
#check Rainbow.Crown.degree
#print axioms Rainbow.Crown.degree
#check Rainbow.Crown.degree_two
#print axioms Rainbow.Crown.degree_two
#check Rainbow.charge
#print axioms Rainbow.charge
#check Rainbow.square_delete
#print axioms Rainbow.square_delete
#check Rainbow.forbidden_clean
#print axioms Rainbow.forbidden_clean
#check Rainbow.find_red
#print axioms Rainbow.find_red
#check Rainbow.cycle_delete
#print axioms Rainbow.cycle_delete
#check Rainbow.double_bound
#print axioms Rainbow.double_bound
#check Rainbow.targets_cover
#print axioms Rainbow.targets_cover
#check Rainbow.Crown.forced
#print axioms Rainbow.Crown.forced
#check Rainbow.Crown.Eight.build
#print axioms Rainbow.Crown.Eight.build
#check Rainbow.Crown.Eight.pass
#print axioms Rainbow.Crown.Eight.pass
#check Rainbow.Crown.Eight.needs_edge
#print axioms Rainbow.Crown.Eight.needs_edge
#check Rainbow.Crown.Eight.counterexample
#print axioms Rainbow.Crown.Eight.counterexample
#check Rainbow.Crown.Eight.separation
#print axioms Rainbow.Crown.Eight.separation
#check Rainbow.layer_nested
#print axioms Rainbow.layer_nested
#check Rainbow.layer_sub
#print axioms Rainbow.layer_sub
#check Rainbow.layer_next
#print axioms Rainbow.layer_next
#check Rainbow.place_forest
#print axioms Rainbow.place_forest
#check Rainbow.layer_mass
#print axioms Rainbow.layer_mass
#check Rainbow.layer_supply
#print axioms Rainbow.layer_supply
#check Rainbow.embed_pseudoforest
#print axioms Rainbow.embed_pseudoforest
#check Rainbow.ring_next
#print axioms Rainbow.ring_next
#check Rainbow.Rings.info
#print axioms Rainbow.Rings.info
#check Rainbow.ForestOver.info
#print axioms Rainbow.ForestOver.info
#check Rainbow.ForestOver.mono
#print axioms Rainbow.ForestOver.mono
#check Rainbow.one_ring
#print axioms Rainbow.one_ring
#check Rainbow.Graph.degree_two
#print axioms Rainbow.Graph.degree_two
#check Rainbow.Graph.find_cycle
#print axioms Rainbow.Graph.find_cycle
#check Rainbow.Graph.Circuit.sub
#print axioms Rainbow.Graph.Circuit.sub
#check Rainbow.Graph.Circuit.arc
#print axioms Rainbow.Graph.Circuit.arc
#check Rainbow.Graph.Circuit.two
#print axioms Rainbow.Graph.Circuit.two
#check Rainbow.Graph.Circuit.neighbors
#print axioms Rainbow.Graph.Circuit.neighbors
#check Rainbow.Graph.Circuit.exhaust
#print axioms Rainbow.Graph.Circuit.exhaust
#check Rainbow.Graph.Circuit.avoid
#print axioms Rainbow.Graph.Circuit.avoid
#check Rainbow.Graph.orient_regular
#print axioms Rainbow.Graph.orient_regular
#check Rainbow.Graph.orient
#print axioms Rainbow.Graph.orient
#check Rainbow.Graph.oriented
#print axioms Rainbow.Graph.oriented
#check Rainbow.cyclic_copy_ring
#print axioms Rainbow.cyclic_copy_ring
#check Rainbow.RingSupply.spare
#print axioms Rainbow.RingSupply.spare
#check Rainbow.tint_eq
#print axioms Rainbow.tint_eq
#check Rainbow.place_rings
#print axioms Rainbow.place_rings
#check Rainbow.Layer.bad_total
#print axioms Rainbow.Layer.bad_total
#check Rainbow.Layer.spill_bound
#print axioms Rainbow.Layer.spill_bound
#check Rainbow.Layer.energy
#print axioms Rainbow.Layer.energy
#check Rainbow.Layer.finish
#print axioms Rainbow.Layer.finish
#check Rainbow.square_bound
#print axioms Rainbow.square_bound
#check Rainbow.square
#print axioms Rainbow.square
#check Rainbow.cycle_bound
#print axioms Rainbow.cycle_bound
#check Rainbow.bound_mono
#print axioms Rainbow.bound_mono
#check Rainbow.protected_ring
#print axioms Rainbow.protected_ring
#check Rainbow.force
#print axioms Rainbow.force
#check Rainbow.Crown.dispersed
#print axioms Rainbow.Crown.dispersed
#check Rainbow.Crown.finite
#print axioms Rainbow.Crown.finite
#check Rainbow.Crown.joint
#print axioms Rainbow.Crown.joint
#check Rainbow.mentions_total
#print axioms Rainbow.mentions_total
#check Rainbow.rare
#print axioms Rainbow.rare
#check Rainbow.frequent_card
#print axioms Rainbow.frequent_card
#check Rainbow.light
#print axioms Rainbow.light
#check Rainbow.heavy_mass
#print axioms Rainbow.heavy_mass
#check Rainbow.row_sum_le
#print axioms Rainbow.row_sum_le
#check Rainbow.centres
#print axioms Rainbow.centres
#check Rainbow.ForestOver.bounds
#print axioms Rainbow.ForestOver.bounds
#check Rainbow.ForestOver.orient
#print axioms Rainbow.ForestOver.orient
#check Rainbow.fringe_layers
#print axioms Rainbow.fringe_layers
#check Rainbow.Graph.copy_iff
#print axioms Rainbow.Graph.copy_iff
#check Rainbow.Graph.universal_iff
#print axioms Rainbow.Graph.universal_iff
#check Rainbow.Graph.threshold
#print axioms Rainbow.Graph.threshold
#check Rainbow.Graph.edge_insert
#print axioms Rainbow.Graph.edge_insert
#check Rainbow.Graph.connected_sparse
#print axioms Rainbow.Graph.connected_sparse
#check Rainbow.Graph.dense_cycle
#print axioms Rainbow.Graph.dense_cycle
#check Rainbow.Graph.unicyclic_threshold
#print axioms Rainbow.Graph.unicyclic_threshold
#check Rainbow.mem_ends
#print axioms Rainbow.mem_ends
#check Rainbow.EndPath.close
#print axioms Rainbow.EndPath.close
#check Rainbow.end_step
#print axioms Rainbow.end_step
#check Rainbow.thin_bound
#print axioms Rainbow.thin_bound
#check Rainbow.guards
#print axioms Rainbow.guards
#check Rainbow.log_increment
#print axioms Rainbow.log_increment
#check Rainbow.harmonic
#print axioms Rainbow.harmonic
#check Rainbow.Petals.mentions_total
#print axioms Rainbow.Petals.mentions_total
#check Rainbow.Petals.rare
#print axioms Rainbow.Petals.rare
#check Rainbow.Petals.frequent_card
#print axioms Rainbow.Petals.frequent_card
#check Rainbow.Petals.rare_union
#print axioms Rainbow.Petals.rare_union
#check Rainbow.Crown.preserve
#print axioms Rainbow.Crown.preserve
#check Rainbow.Crown.choose_point
#print axioms Rainbow.Crown.choose_point
#check Rainbow.Crown.flip
#print axioms Rainbow.Crown.flip
#check Rainbow.Crown.raw
#print axioms Rainbow.Crown.raw
#check Rainbow.Crown.edge_ends
#print axioms Rainbow.Crown.edge_ends
#check Rainbow.Crown.depth
#print axioms Rainbow.Crown.depth
#check Rainbow.sparse_lists
#print axioms Rainbow.sparse_lists
#check Rainbow.Layer.load_flip
#print axioms Rainbow.Layer.load_flip
#check Rainbow.Layer.charge_flip
#print axioms Rainbow.Layer.charge_flip
#check Rainbow.Layer.Links.dest
#print axioms Rainbow.Layer.Links.dest
#check Rainbow.Layer.Links.size
#print axioms Rainbow.Layer.Links.size
#check Rainbow.Layer.Links.total
#print axioms Rainbow.Layer.Links.total
#check Rainbow.Layer.Links.cap
#print axioms Rainbow.Layer.Links.cap
#check Rainbow.Layer.Links.floor_bound
#print axioms Rainbow.Layer.Links.floor_bound
#check Rainbow.Layer.Links.cap_all
#print axioms Rainbow.Layer.Links.cap_all
#check Rainbow.Layer.local_square
#print axioms Rainbow.Layer.local_square
#check Rainbow.Layer.reduced
#print axioms Rainbow.Layer.reduced
#check Rainbow.Layer.lists_mass
#print axioms Rainbow.Layer.lists_mass
#check Rainbow.Layer.slice_card
#print axioms Rainbow.Layer.slice_card
#check Rainbow.ModuleColor.parts
#print axioms Rainbow.ModuleColor.parts
#check Rainbow.twins_realize
#print axioms Rainbow.twins_realize
#check Rainbow.module_realize
#print axioms Rainbow.module_realize
#check Rainbow.Layer.visible_sub
#print axioms Rainbow.Layer.visible_sub
#check Rainbow.Layer.observer_bound
#print axioms Rainbow.Layer.observer_bound
#check Rainbow.Crown.rectangle
#print axioms Rainbow.Crown.rectangle
#check Rainbow.Crown.fee
#print axioms Rainbow.Crown.fee
#check Rainbow.Crown.coding
#print axioms Rainbow.Crown.coding
#check Rainbow.Crown.base
#print axioms Rainbow.Crown.base
#check Rainbow.ChainRate.extend_packets
#print axioms Rainbow.ChainRate.extend_packets
#check Rainbow.ChainRate.plan
#print axioms Rainbow.ChainRate.plan
#check Rainbow.low
#print axioms Rainbow.low
#check Rainbow.core_loss
#print axioms Rainbow.core_loss
#check Rainbow.peel
#print axioms Rainbow.peel
#check Rainbow.Crown.place_part
#print axioms Rainbow.Crown.place_part
#check Rainbow.Crown.place
#print axioms Rainbow.Crown.place
#check Rainbow.Crown.slice_size
#print axioms Rainbow.Crown.slice_size
#check Rainbow.Crown.repeat_degree
#print axioms Rainbow.Crown.repeat_degree
#check Rainbow.Layer.prune
#print axioms Rainbow.Layer.prune
#check Rainbow.radial_bound
#print axioms Rainbow.radial_bound
#check Rainbow.Layer.leaves_le
#print axioms Rainbow.Layer.leaves_le
#check Rainbow.Layer.height_le
#print axioms Rainbow.Layer.height_le
#check Rainbow.Layer.height_attained
#print axioms Rainbow.Layer.height_attained
#check Rainbow.Layer.low_card
#print axioms Rainbow.Layer.low_card
#check Rainbow.Realization.glue_sym
#print axioms Rainbow.Realization.glue_sym
#check Rainbow.Realization.glue_mass
#print axioms Rainbow.Realization.glue_mass
#check Rainbow.Realization.glue_cycle
#print axioms Rainbow.Realization.glue_cycle
#check Rainbow.Realization.on_set
#print axioms Rainbow.Realization.on_set
#check Rainbow.realize
#print axioms Rainbow.realize
#check Rainbow.Cuts.packets_commute
#print axioms Rainbow.Cuts.packets_commute
#check Rainbow.Cuts.with_ready
#print axioms Rainbow.Cuts.with_ready
#check Rainbow.Cuts.packet_progress
#print axioms Rainbow.Cuts.packet_progress
#check Rainbow.Cuts.grow_packets
#print axioms Rainbow.Cuts.grow_packets
#check Rainbow.Cuts.trim_packets
#print axioms Rainbow.Cuts.trim_packets
#check Rainbow.Cuts.reserve_packets
#print axioms Rainbow.Cuts.reserve_packets
#check Rainbow.deep_sub
#print axioms Rainbow.deep_sub
#check Rainbow.deep_loss
#print axioms Rainbow.deep_loss
#check Rainbow.step_out
#print axioms Rainbow.step_out
#check Rainbow.return_path
#print axioms Rainbow.return_path
#check Rainbow.seed
#print axioms Rainbow.seed
#check Rainbow.return_forced
#print axioms Rainbow.return_forced
#check Rainbow.square_low
#print axioms Rainbow.square_low
#check Rainbow.block_lists
#print axioms Rainbow.block_lists
#check Rainbow.no_roots
#print axioms Rainbow.no_roots
#check Rainbow.supply_mono
#print axioms Rainbow.supply_mono
#check Rainbow.logCard_mono
#print axioms Rainbow.logCard_mono
#check Rainbow.mem_abundant
#print axioms Rainbow.mem_abundant
#check Rainbow.rotate_root
#print axioms Rainbow.rotate_root
#check Rainbow.Layer.Links.band_row
#print axioms Rainbow.Layer.Links.band_row
#check Rainbow.ChainRate.regular
#print axioms Rainbow.ChainRate.regular
#check Rainbow.ChainRate.Regular.cube
#print axioms Rainbow.ChainRate.Regular.cube
#check Rainbow.ChainRate.Regular.log_bound
#print axioms Rainbow.ChainRate.Regular.log_bound
#check Rainbow.ChainRate.formula
#print axioms Rainbow.ChainRate.formula
#check Rainbow.ChainRate.Regular.one
#print axioms Rainbow.ChainRate.Regular.one
#check Rainbow.Layer.screen
#print axioms Rainbow.Layer.screen
#check Rainbow.Crown.exchange
#print axioms Rainbow.Crown.exchange
#check Rainbow.Crown.narrower
#print axioms Rainbow.Crown.narrower
#check Rainbow.Crown.restrict
#print axioms Rainbow.Crown.restrict
#check Rainbow.Crown.at_most_one
#print axioms Rainbow.Crown.at_most_one
#check Rainbow.Crown.side
#print axioms Rainbow.Crown.side
#check Rainbow.Crown.merge
#print axioms Rainbow.Crown.merge
#check Rainbow.Crown.union_rule
#print axioms Rainbow.Crown.union_rule
#check Rainbow.Crown.union_order
#print axioms Rainbow.Crown.union_order
#check Rainbow.witness
#print axioms Rainbow.witness
#check Rainbow.square_witness
#print axioms Rainbow.square_witness
#check Rainbow.simultaneous
#print axioms Rainbow.simultaneous
#check Rainbow.mem_fault
#print axioms Rainbow.mem_fault
#check Rainbow.listed_spokes
#print axioms Rainbow.listed_spokes
#check Rainbow.listed_row
#print axioms Rainbow.listed_row
#check Rainbow.Graph.part_acyclic
#print axioms Rainbow.Graph.part_acyclic
#check Rainbow.Graph.copy_split_one
#print axioms Rainbow.Graph.copy_split_one
#check Rainbow.Sparse.used
#print axioms Rainbow.Sparse.used
#check Rainbow.Sparse.room
#print axioms Rainbow.Sparse.room
#check Rainbow.fresh
#print axioms Rainbow.fresh
#check Rainbow.next_trail
#print axioms Rainbow.next_trail
#check Rainbow.Sparse.path
#print axioms Rainbow.Sparse.path
#check Rainbow.collision
#print axioms Rainbow.collision
#check Rainbow.Sparse.cycle
#print axioms Rainbow.Sparse.cycle
#check Rainbow.big_star
#print axioms Rainbow.big_star
#check Rainbow.Crown.split
#print axioms Rainbow.Crown.split
#check Rainbow.Crown.ring_local
#print axioms Rainbow.Crown.ring_local
#check Rainbow.Crown.touch
#print axioms Rainbow.Crown.touch
#check Rainbow.Crown.strip
#print axioms Rainbow.Crown.strip
#check Rainbow.Crown.peel_ring
#print axioms Rainbow.Crown.peel_ring
#check Rainbow.RingIn.copy
#print axioms Rainbow.RingIn.copy
#check Rainbow.family_budget
#print axioms Rainbow.family_budget
#check Rainbow.pseudoforest_divisor
#print axioms Rainbow.pseudoforest_divisor
#check Rainbow.pseudoforest_lower
#print axioms Rainbow.pseudoforest_lower
#check Rainbow.square_lower
#print axioms Rainbow.square_lower
#check Rainbow.cyclic_upper
#print axioms Rainbow.cyclic_upper
#check Rainbow.pseudoforest_threshold
#print axioms Rainbow.pseudoforest_threshold
#check Rainbow.cycle_threshold
#print axioms Rainbow.cycle_threshold
#check Rainbow.square_threshold
#print axioms Rainbow.square_threshold
#check Rainbow.Crown.down
#print axioms Rainbow.Crown.down
#check Rainbow.Crown.subpool
#print axioms Rainbow.Crown.subpool
#check Rainbow.Crown.remaining
#print axioms Rainbow.Crown.remaining
#check Rainbow.Crown.tiers
#print axioms Rainbow.Crown.tiers
#check Rainbow.Crown.mem_pred
#print axioms Rainbow.Crown.mem_pred
#check Rainbow.Crown.sink
#print axioms Rainbow.Crown.sink
#check Rainbow.mem_vert
#print axioms Rainbow.mem_vert
#check Rainbow.mem_link
#print axioms Rainbow.mem_link
#check Rainbow.verts_le
#print axioms Rainbow.verts_le
#check Rainbow.links_le
#print axioms Rainbow.links_le
#check Rainbow.Trail.start
#print axioms Rainbow.Trail.start
#check Rainbow.snoc_old
#print axioms Rainbow.snoc_old
#check Rainbow.snoc_last
#print axioms Rainbow.snoc_last
#check Rainbow.add_inj
#print axioms Rainbow.add_inj
#check Rainbow.Trail.diff_snoc
#print axioms Rainbow.Trail.diff_snoc
#check Rainbow.Trail.step
#print axioms Rainbow.Trail.step
#check Rainbow.Trail.close
#print axioms Rainbow.Trail.close
#check Rainbow.verts_snoc
#print axioms Rainbow.verts_snoc
#check Rainbow.links_snoc
#print axioms Rainbow.links_snoc
#check Rainbow.Trail.clean
#print axioms Rainbow.Trail.clean
#check Rainbow.RingIn.mono
#print axioms Rainbow.RingIn.mono
#check Rainbow.Cuts.parameters
#print axioms Rainbow.Cuts.parameters
#check Rainbow.upper
#print axioms Rainbow.upper
#check Rainbow.Cuts.refund
#print axioms Rainbow.Cuts.refund
#check Rainbow.Cuts.spent
#print axioms Rainbow.Cuts.spent
#check Rainbow.Cuts.afford
#print axioms Rainbow.Cuts.afford
#check Rainbow.Cuts.splitCut
#print axioms Rainbow.Cuts.splitCut
#check Rainbow.Cuts.star
#print axioms Rainbow.Cuts.star
#check Rainbow.Cuts.pull
#print axioms Rainbow.Cuts.pull
#check Rainbow.Cuts.pullMany
#print axioms Rainbow.Cuts.pullMany
#check Rainbow.Cuts.base
#print axioms Rainbow.Cuts.base
#check Rainbow.Cuts.emptyReady
#print axioms Rainbow.Cuts.emptyReady
#check Rainbow.Cuts.manyZero
#print axioms Rainbow.Cuts.manyZero
#check Rainbow.Cuts.manyOne
#print axioms Rainbow.Cuts.manyOne
#check Rainbow.Cuts.stepEdges
#print axioms Rainbow.Cuts.stepEdges
#check Rainbow.Cuts.twice
#print axioms Rainbow.Cuts.twice
#check Rainbow.Cuts.cross
#print axioms Rainbow.Cuts.cross
#check Rainbow.Cuts.least
#print axioms Rainbow.Cuts.least
#check Rainbow.Cuts.clusters
#print axioms Rainbow.Cuts.clusters
#check Rainbow.Cuts.stars
#print axioms Rainbow.Cuts.stars
#check Rainbow.Cuts.grow
#print axioms Rainbow.Cuts.grow
#check Rainbow.Cuts.mass_le
#print axioms Rainbow.Cuts.mass_le
#check Rainbow.Cuts.total_le
#print axioms Rainbow.Cuts.total_le
#check Rainbow.Cuts.mass_spend
#print axioms Rainbow.Cuts.mass_spend
#check Rainbow.Cuts.stillLarge
#print axioms Rainbow.Cuts.stillLarge
#check Rainbow.Cuts.trim
#print axioms Rainbow.Cuts.trim
#check Rainbow.Cuts.reserve
#print axioms Rainbow.Cuts.reserve
#check Rainbow.Cuts.exactOrder
#print axioms Rainbow.Cuts.exactOrder
#check Rainbow.Cuts.extend
#print axioms Rainbow.Cuts.extend
#check Rainbow.Cuts.save
#print axioms Rainbow.Cuts.save
#check Rainbow.Cuts.progress
#print axioms Rainbow.Cuts.progress
#check Rainbow.Cuts.splitSize
#print axioms Rainbow.Cuts.splitSize
#check Rainbow.ChainRate.width
#print axioms Rainbow.ChainRate.width
#check Rainbow.Blade.five
#print axioms Rainbow.Blade.five
#check Rainbow.Fan.mono
#print axioms Rainbow.Fan.mono
#check Rainbow.butterfly_iff
#print axioms Rainbow.butterfly_iff
#check Rainbow.fan_transversals
#print axioms Rainbow.fan_transversals
#check Rainbow.fan_blocks
#print axioms Rainbow.fan_blocks
#check Rainbow.fan_ring
#print axioms Rainbow.fan_ring

run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Rainbow).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"

# Dal paper a Lean

Ogni collegamento apre il sorgente che contiene la dichiarazione. Audit.lean verifica il nome e ricava il modulo dal progetto compilato. Per le ipotesi e i limiti vedere [INDEX.md](INDEX.md) e [ASSUMPTIONS.md](ASSUMPTIONS.md).

| Label | Riga di main.tex | Dichiarazioni principali |
|---|---:|---|
| `th:1` | 535 | [`Plane.Report.th_fixed_files`](ConvexOrthogonal/PlaneGraphs/SolverFinal.lean) · [`Plane.Report.th_fixed_files_expected`](ConvexOrthogonal/PlaneGraphs/SolverFinal.lean) |
| `th:28` | 543 | [`External.sp_compiled`](ConvexOrthogonal/External/FanMachine.lean) · [`SPQR.Instructions.compact_drawing`](ConvexOrthogonal/SeriesParallel/CompactOutput.lean) |
| `th:general-variable-embedding` | 547 | [`External.th_general_variable_embedding`](ConvexOrthogonal/External/DirectEmbedding.lean) · [`SPQR.Mixed.Independent.solve_pass`](ConvexOrthogonal/GeneralBiconnected/DirectPass.lean) · [`SPQR.Mixed.Machine.direct_total`](ConvexOrthogonal/GeneralBiconnected/DirectCountCosts.lean) · [`Flow.Network.Direct.solve`](ConvexOrthogonal/GeneralBiconnected/DirectFlowSolver.lean) |
| `de:2` | 573 | [`Plane`](ConvexOrthogonal/Preliminaries/Embedding.lean) · [`Shape`](ConvexOrthogonal/Preliminaries/Embedding.lean) · [`Plane.Convex`](ConvexOrthogonal/Preliminaries/Embedding.lean) |
| `de:3` | 581 | [`Word`](ConvexOrthogonal/Preliminaries/Words.lean) · [`summary`](ConvexOrthogonal/Preliminaries/Words.lean) · [`caps`](ConvexOrthogonal/Preliminaries/Words.lean) · [`cyclicCaps`](ConvexOrthogonal/Preliminaries/Words.lean) |
| `le:4` | 772 | [`cyclic_identity`](ConvexOrthogonal/Preliminaries/Counts.lean) · [`outer_caps`](ConvexOrthogonal/Preliminaries/Counts.lean) · [`four_caps`](ConvexOrthogonal/Preliminaries/Counts.lean) · [`inner_bound`](ConvexOrthogonal/Preliminaries/Counts.lean) |
| `de:5` | 802 | [`SPQR.Data.expansion`](ConvexOrthogonal/Preliminaries/Expansions.lean) · [`SPQR.Data.augmented`](ConvexOrthogonal/Preliminaries/Expansions.lean) · [`Region.Marking.regular_iff`](ConvexOrthogonal/GeneralBiconnected/RegularExtension.lean) |
| `le:tamassia` | 1289 | [`External.Tamassia`](ConvexOrthogonal/External/Geometry.lean) |
| `le:convex` | 1307 | [`External.PolygonCriterion`](ConvexOrthogonal/External/Geometry.lean) · [`External.criteria`](ConvexOrthogonal/External/Geometry.lean) |
| `le:spqr` | 1320 | [`External.SPOrders`](ConvexOrthogonal/External/SPQR.lean) · [`External.MixedOrders`](ConvexOrthogonal/External/MixedOrders.lean) · [`SPQR.Normalized.total`](ConvexOrthogonal/GeneralBiconnected/StarSize.lean) |
| `le:9` | 1599 | [`le_9`](ConvexOrthogonal/PlaneGraphs/FaceFlow.lean) · [`le_9_outer`](ConvexOrthogonal/PlaneGraphs/FaceFlow.lean) |
| `le:10` | 1618 | [`Normalization.le_10`](ConvexOrthogonal/PlaneGraphs/Normalization.lean) · [`Normalization.uniform_of_best`](ConvexOrthogonal/PlaneGraphs/Normalization.lean) |
| `de:11` | 1764 | [`Plane.subdivision`](ConvexOrthogonal/PlaneGraphs/Subdivision.lean) · [`Layout`](ConvexOrthogonal/PlaneGraphs/Network.lean) |
| `le:12` | 1785 | [`Plane.le_12_sound`](ConvexOrthogonal/PlaneGraphs/Correctness.lean) · [`Plane.le_12_complete`](ConvexOrthogonal/PlaneGraphs/Correctness.lean) |
| `co:14` | 1853 | [`Plane.Outer.Batch.co_14_all_files`](ConvexOrthogonal/PlaneGraphs/AllTrialsEmbeddings.lean) · [`Plane.Outer.Batch.co_14_all_files_expected`](ConvexOrthogonal/PlaneGraphs/AllTrialsEmbeddings.lean) |
| `le:boundary-faces` | 1897 | [`SPQR.Rotations.observation`](ConvexOrthogonal/GeneralBiconnected/BoundaryObservation.lean) · [`SPQR.Rotations.interval_observation`](ConvexOrthogonal/GeneralBiconnected/BoundaryObservation.lean) |
| `de:19` | 1906 | [`PartialShape`](ConvexOrthogonal/SeriesParallel/Partial.lean) · [`Region.Marking.regular_iff`](ConvexOrthogonal/GeneralBiconnected/RegularExtension.lean) |
| `de:state` | 1912 | [`State`](ConvexOrthogonal/SeriesParallel/States.lean) · [`PortRecord`](ConvexOrthogonal/SeriesParallel/States.lean) · [`PartialShape.HasState`](ConvexOrthogonal/SeriesParallel/Ports.lean) |
| `le:20` | 2036 | [`PartialShape.le_20`](ConvexOrthogonal/SeriesParallel/Partial.lean) · [`StateCode.constant_bound`](ConvexOrthogonal/SeriesParallel/StateCount.lean) |
| `le:21` | 2121 | [`Counts.le_21a`](ConvexOrthogonal/SeriesParallel/Summaries.lean) · [`Oracle.Seam.Disk.le_21_complete_embedding`](ConvexOrthogonal/GeneralBiconnected/ContextEmbedding.lean) · [`Oracle.Seam.OpenDisk.le_21_partial_embedding`](ConvexOrthogonal/GeneralBiconnected/ContextOpenSubstitution.lean) |
| `le:22` | 2270 | [`SPQR.Rotations.le_22_regular`](ConvexOrthogonal/GeneralBiconnected/TrimOrders.lean) · [`SPQR.Rotations.le_22_interval`](ConvexOrthogonal/GeneralBiconnected/TrimInterval.lean) |
| `le:23` | 2359 | [`Chain.le_23_cost`](ConvexOrthogonal/SeriesParallel/ChainCost.lean) · [`Chain.le_23_short_optimum`](ConvexOrthogonal/SeriesParallel/ChainTable.lean) · [`SPQR.Meter.le_23_time`](ConvexOrthogonal/SeriesParallel/ChainMeter.lean) |
| `le:24` | 2386 | [`Series.le_24`](ConvexOrthogonal/SeriesParallel/SeriesEquivalence.lean) |
| `co:series` | 2504 | [`Series.co_series`](ConvexOrthogonal/SeriesParallel/SeriesTable.lean) · [`Series.series_minimum`](ConvexOrthogonal/SeriesParallel/SeriesMinimum.lean) |
| `le:25` | 2642 | [`Parallel.le_25`](ConvexOrthogonal/SeriesParallel/ParallelEquivalence.lean) · [`Parallel.le_25_orders`](ConvexOrthogonal/SeriesParallel/ParallelEquivalence.lean) |
| `le:26` | 2802 | [`Triple.le_26`](ConvexOrthogonal/SeriesParallel/TripleOrders.lean) · [`Triple.le_26_ordered`](ConvexOrthogonal/SeriesParallel/TripleEquivalence.lean) |
| `co:parallel` | 2876 | [`Parallel.parallel_minimum`](ConvexOrthogonal/SeriesParallel/ParallelMinimum.lean) · [`Triple.triple_minimum`](ConvexOrthogonal/SeriesParallel/TripleMinimum.lean) |
| `le:all-tables` | 2973 | [`SPQR.Instructions.le_all_tables`](ConvexOrthogonal/SeriesParallel/TwoPass.lean) · [`SPQR.Instructions.indexed_two_passes`](ConvexOrthogonal/SeriesParallel/ArrayTotal.lean) |
| `le:27` | 3054 | [`Plane.Removal.le_27`](ConvexOrthogonal/SeriesParallel/RealClosure.lean) |
| `co:closure` | 3065 | [`Plane.Removal.co_closure`](ConvexOrthogonal/SeriesParallel/ClosureCost.lean) · [`SPQR.Meter.rootScan_linear`](ConvexOrthogonal/SeriesParallel/CompactTrial.lean) |
| `le:three-cap-root` | 3246 | [`SPQR.Rotations.le_three_cap_root`](ConvexOrthogonal/GeneralBiconnected/InheritTree.lean) |
| `le:compat-substitution` | 3402 | [`Compatibility.compat_substitution_linear`](ConvexOrthogonal/GeneralBiconnected/Compatibility.lean) · [`Compatibility.compat_substitution_cyclic`](ConvexOrthogonal/GeneralBiconnected/Compatibility.lean) |
| `le:closed-transitions` | 3491 | [`Table.series_closed`](ConvexOrthogonal/GeneralBiconnected/ClosedTables.lean) · [`Table.parallel_closed`](ConvexOrthogonal/GeneralBiconnected/ClosedTables.lean) · [`Table.triple_closed`](ConvexOrthogonal/GeneralBiconnected/ClosedTables.lean) · [`SPQR.Gate.retrieve`](ConvexOrthogonal/GeneralBiconnected/DominanceGate.lean) |
| `obs:forced-sectors` | 3509 | [`Lens.RStar.obs_forced_sectors`](ConvexOrthogonal/GeneralBiconnected/LensForced.lean) |
| `le:intrinsic-lens` | 3599 | [`Lens.intrinsic_lens`](ConvexOrthogonal/GeneralBiconnected/LensGraph.lean) · [`Lens.Embedding.reach`](ConvexOrthogonal/GeneralBiconnected/LensEmbedding.lean) |
| `le:lens-gadgets` | 3937 | [`Chain.Gadget.le_lens_gadgets_chain`](ConvexOrthogonal/GeneralBiconnected/ChainGadget.lean) · [`Lens.Embedding.exact_lens`](ConvexOrthogonal/GeneralBiconnected/LensCost.lean) |
| `le:frozen-word-length` | 4187 | [`Frozen.le_frozen_word_length`](ConvexOrthogonal/GeneralBiconnected/DirectQueryCorrect.lean) |
| `le:terminal-requirements` | 4941 | [`PathFlow.le_terminal_requirements`](ConvexOrthogonal/GeneralBiconnected/PathFlow.lean) · [`PathFlow.masked_iff`](ConvexOrthogonal/GeneralBiconnected/PathFlow.lean) |
| `co:query-network` | 5165 | [`Oracle.Layout.co_query_network`](ConvexOrthogonal/GeneralBiconnected/DirectQueryCorrect.lean) · [`Oracle.Layout.co_query_network_rows`](ConvexOrthogonal/GeneralBiconnected/DirectQueryRows.lean) |
| `le:compatible-R-oracle` | 5188 | [`SPQR.Rotations.Setup.le_compatible_R_oracle`](ConvexOrthogonal/GeneralBiconnected/DirectOracle.lean) · [`SPQR.Rotations.Setup.answer`](ConvexOrthogonal/GeneralBiconnected/RAllValues.lean) · [`SPQR.Mixed.Independent.solve_table`](ConvexOrthogonal/GeneralBiconnected/DirectCountTable.lean) · [`Oracle.Layout.Indexed.direct`](ConvexOrthogonal/GeneralBiconnected/DirectQuerySolver.lean) · [`SPQR.RStep.assemble`](ConvexOrthogonal/GeneralBiconnected/StoredOriginal.lean) |
| `th:internal-faces-fixed` | 5250 | [`Plane.Report.th_fixed_files`](ConvexOrthogonal/PlaneGraphs/SolverFinal.lean) · [`Plane.Report.th_fixed_files_expected`](ConvexOrthogonal/PlaneGraphs/SolverFinal.lean) · [`Layout.contracted_iff`](ConvexOrthogonal/Conclusions/Internal.lean) |

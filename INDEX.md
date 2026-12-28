# Indice di main.tex

I nomi Lean sono relativi a ConvexOrthogonal. La riga si riferisce al sorgente LaTeX del manoscritto arXiv identificato in PROGRESS.md. Per i collegamenti diretti alle prove vedere [LABELS.md](LABELS.md). Per le ipotesi e le unità di costo leggere [ASSUMPTIONS.md](ASSUMPTIONS.md), in particolare la verifica 40.

## §1 Introduction

- 1.1 `th:1` (553) — `Plane.Report.th_fixed_files` e `.th_fixed_files_expected` per i due tempi uniformi con indicizzazione, albero DFS, file del risolutore e dell'arrotondamento, emissione di settori e pieghe. `Plane.Report.generated` per la decisione, l'ottimalità e il limite 33.540n nel modello a record con identificatori d'ingresso. Ipotesi esterne e misurabilità esplicite. `Plane.th_1_feasible`, `.th_1_budget`, `.th_1_optimal`, `.network_size`, `External.budget`, `Layout.Index.feasible_iff`, `.attainable_iff`, `.total_supply`, `Plane.indexed_feasible_iff`, `.indexed_optimal`, `.th_1_augmented`. Provato il trasferimento a reti indicizzate con artificiali connesse e bilancio nullo. `Plane.Partitions.index`, `.supply` ricavano gli indici e il bilancio. `Layout.Index.gamma_eq`, `.arc_data`, `.positive_supply_bound` per i dati della rete. `Plane.th_1_decision`, `.network_connected`, `.augmented_size` costruiscono il supporto artificiale. `Plane.augmented_spherical`, `.simple_spherical`, `.th_1_tree`, `.th_1_fractional`, `.th_1_invocation` coprono planarità, albero, ottimi reali e chiamata effettiva.

- 1.2 `th:28` (561) — `External.sp_compiled` e `SPQR.Cycles.fanMachine` includono la produzione eseguibile delle istruzioni e la sua stima in scansioni, dato l'albero SPQR numerato. `External.sp_original_cycles` include cicli S originari e l'emissione esplicita con costo lineare (`SPQR.Instructions.compact_drawing`, `Recover.Compact.Tape.Represents.faces`). `External.sp_compact` comprende calcolo del valore, ordine in profondità, specifiche dei poli, scansioni per una soluzione compatta con numero lineare di record, correttezza della decodifica e uguaglianza con il minimo geometrico. `External.sp_cut_passes` produce le istruzioni da un albero normalizzato, verifica anche il valore del testimone e il costo lineare delle scansioni nel modello di `ArrayMeter` con indirizzamento già fornito. `SPQR.Instructions.th_28_cost`, `.th_28_passes`, `External.th_28`, `.th_28_optimum`, `.th_28_infeasible` collegano due visite e chiusura eseguibili al minimo su tutti gli embedding, data una decomposizione normalizzata e il risultato esterno sugli ordini ciclici. La copertura dei tagli è ora provata (`Plan.builds`, `.remove`, `SPQR.Instructions.insert`, `.complete`). `SPQR.Instructions.array_cost`, `.linear_passes` per la versione su array. `SPQR.Instructions.optimize` restituisce una soluzione ottima o la prova di infattibilità. `SPQR.Instructions.th_28` ne verifica il valore. `SPQR.Instructions.trial_price` e `.array_price` danno un limite di 7 per arco e di 14n sul costo complessivo.

- 1.3 `th:general-variable-embedding` (565) — `External.th_general_variable_embedding` combina il minimo geometrico, il test d’infattibilità e il risultato della ricostruzione con il limite deterministico n^(5+o(1)) nel modello di costo descritto in ASSUMPTIONS.md. La costante per ciascun ε è uniforme su tutti gli input. Vedere §5.4.

## §2 Preliminaries

- 2.1 `de:2` (593) — `Plane`, `Shape`, `Plane.Convex`, `Plane.cost`, `External.Representation` parametrico sui disegni.

- 2.2 `de:3` (601) — definizioni sulle parole in Preliminaries.Words, `strip`, `rot`, `summary`, `bar`, `NoPair`, `CyclicNoPair`, `pairs`, `cyclicPairs`, `caps`, `cyclicCaps`. `rot_count` verifica il conteggio.

- 2.3 `le:4` (794) — provato in Preliminaries.Counts, `cyclic_identity`, `outer_caps`, `four_caps`, `inner_bound`, `inner_eq`, `caps_eq`, `outer_bounds`.

- 2.4 `de:5` (824) — parte combinatoria `SPQR.Data.expansion`, `.poles`, `.augmented`, `.partition`, `.children`, `.single_edge`, `.complement`, `SPQR.Tree.unique_child`. `Region.Marking.regular_iff` per l'estensione mediante riferimento fresco. `SPQR.Cuts`, `.spec`, `.port`, `.all_named`, `.trials` verificano le specifiche dei poli sui due lati di tagli etichettati e la chiusura su tutti i dart. `SPQR.Cuts.portsFromMatrix_eq` e `.localPorts_eq` ricavano le liste con due algoritmi eseguibili. Il secondo propaga solo le incidenze ai poli.

- 2.5 `le:tamassia` (1314) — riferimento esterno `External.Tamassia` su embedding fissato. Settori di ampiezza quattro fuori da questa interfaccia.

- 2.6 `le:convex` (1332) — riferimento esterno `External.PolygonCriterion`, `External.criteria`.

- 2.7 `le:spqr` (1345) — `External.SPOrders`, `External.MixedOrders` isolano la direzione citata in ref12 e ref13 per le rotazioni di una decomposizione data. `SPQR.Gate.rotate_mem`, `SPQR.Mirrors.rotate_mem`, `SPQR.Rotations.equation`, `.rotate_mem`, `External.MixedOrders.orders` per la generazione delle rotazioni, `SPQR.Normalized.total` per le dimensioni. L'albero SPQR originale e le numerazioni dei cicli S sono dati. `SPQR.Fan.prefix_iff`, `.suffix_iff`, `SPQR.Cycles.intersection`, `.cuts`, `.decomposition`, `.linear` e `.rigid` verificano il raffinamento, gli intervalli e la conservazione dei dati R. `Plane.Outer.Incidence.Triconnected.without`, `Plane.Outer.Incidence.Rows.retained`, `.joined`, `Plane.Opening.planar`, `SPQR.RStar.mirrors` e `SPQR.Skeletons.opened` ricavano le due rotazioni di ogni nodo R e i nomi dei figli dallo scheletro etichettato. L'esistenza usa il risultato standard `External.BiconnectedBoundaries`. `SPQR.Cuts.Decomposition`, `.sp`, `.mixed` e `.generated` derivano le istruzioni e gli ordini da un albero etichettato con scheletri S già triangolari. `External.PertinentOrders.includes` per le rotazioni con poli marcati. `SPQR.Traversal.sweeps` e `.full` per l'ordine in profondità da una foglia. `SPQR.Cuts.inherited` giustifica il passaggio delle incidenze fra messaggi.

## §3 Plane Graphs

### Two Ingredients — `sec:3.1`

- 3.1 `le:9` (1626) — provato in PlaneGraphs.FaceFlow, `le_9`, `le_9_outer`.

- 3.2 `le:10` (1645) — dimostrato nel modello combinatorio, `Normalization.le_10` e `Normalization.uniform_of_best`.

### Constructing the Network — `sec:3.2`

- 3.3 `de:11` (1793) — `Plane.subdivision`, `Layout`, `Angular.Valid`, `Angular.Balanced`, `FaceArcs.Cycle`, `Layout.Feasible`, `Layout.cost`.

### Correctness of the Network — `sec:3.3`

- 3.4 `le:12` (1814) — dimostrato nel modello combinatorio, `Plane.le_12_sound`, `Plane.le_12_complete`, `Plane.subdivide`, `Plane.suppress`.

### Algorithm and Proof of Theorem 1.1 — `sec:3.4`

- 3.5 `co:14` (1882) — `Plane.Outer.Incidence.Rows.unique_rotations`, `.source`, `Plane.Outer.co_14_triconnected_deterministic` e `.co_14_triconnected_randomized` per il grafo triconnesso a incidenze assegnate. Trattano le copie parallele con `Plane.Outer.Incidence.copies`, `.Rows.opposite` e riordinamento globale, usando `External.Whitney`, `.DeleteCopies` e `.FaceBoundaries`. `Plane.Outer.co_14_calls`, `.co_14_calls_deterministic`, `.co_14_calls_randomized` per l'invocazione dei solver. Tempi condizionati come in th:1. `Plane.Outer.Batch.co_14_all_files` e `.co_14_all_files_expected` collegano le chiamate effettive e il confronto tra trial con i risultati su tutte le immersioni del triconnesso.

## §4 Series-Parallel Graphs

### Typed Interface States — `sec:4.1`

- 4.1 `le:boundary-faces` (1926) — `SPQR.Rotations.observation` e `.interval_observation` per tutte le direzioni e gli intervalli S dopo normalizzazione. Nessun punto di taglio, `Boundary.Names.simple` per le frontiere semplici e il digono, ordini indotti per filtraggio (`Plane.Induced.exact`), facce distinte e cammini come fattori ciclici in ogni embedding. Si usano copertura SPQR degli ordini, incidenze e `External.BiconnectedBoundaries` da tre vertici in su. `Plane.Removal.rotation_iff`, `.connected_iff`, `.simple_faces_iff` per l'arco di riferimento.

- 4.2 `de:19` (1935) — `PartialShape`, `Region.pertinent`, `Plane.RegularBoundary`, `PartialShape.AtPole`. `SPQR.Rotations.represents`, `.actual` e `External.PertinentOrders.regular` per la corrispondenza tra generazione dagli scheletri e immersioni marcate. `Plane.Removal.simple_faces_iff` per la semplicità dopo aggiunta dell'arco di riferimento. `Region.Marking.extend` e `Region.Extends.restrict` per l'equivalenza con un embedding aumentato.

- 4.3 `de:state` (1941) — `State`, `Realizable`, `PortRecord.Matches`, `PortRecord.Compatible`, `PartialShape.HasState`, `PartialShape.exists_state`, `Table.exactCost`.

- 4.4 `le:20` (2065) — `PartialShape.balance`, `PartialShape.le_20` sui dati di bordo e sulle partizioni di un embedding, `State.rotation_bounds`, `State.rotation_bounds_II`, `StateCode.constant_bound` per stati. `Enumeration.mem_states`, `.mem_all`, `.length_bound` dimostrano completezza e limite dell'enumeratore eseguibile.

- 4.5 `le:21` (2150) — Per (a) `Counts.le_21a`, `Counts.tests`. Per (b) `PartialShape.HasState.replace`, `PartialShape.SameInContext.linear`, `.cyclic`, `Oracle.Seam.Replacement.le_21_partial`, `.le_21_complete`, `.lengthCost` dimostrano la sostituzione con embedding, settori e costo per contesti combinatori dati mediante scheletro. `Oracle.Seam.Embedded.open_simple` consente ponti. `Oracle.Seam.Skeleton.contract`, `.contract_closed`, `.contract_open` ricavano le proprietà dei blocchi da quelle dell'espansione. `Oracle.Seam.Replacement.le_21_partial_read` e `.le_21_complete_read` derivano i settori dal disegno. `Disk.pieces` e `Packing.extract_with_hidden` per la partizione e i fattori ciclici. `Oracle.Seam.Disk.le_21_complete_embedding` e `Oracle.Seam.OpenDisk.le_21_partial_embedding` estraggono il contesto dalle rotazioni e dai fattori dell'espansione e concludono la sostituzione per embedding completi e parziali.

- 4.6 `le:22` (2299) — `SPQR.Rotations.le_22_regular`, `.le_22_interval`, `.exact_edges`, `SPQR.Inherits.trans`, `.angles`, `.words` per ogni rappresentazione parziale regolare anche senza stato, con i due poli marcati e l'ordine ciclico SPQR. Copre i discendenti e gli intervalli S di tutti i figli nell'albero raffinato di riga 906. `SPQR.Rotations.le_22` produce anche lo stato del figlio se il genitore ne possiede uno. Per G−e si vedano `Plane.removal_at`, `Plane.Removal.partitions`, `.sectors`, `.restrict`, `.three_cap_restriction`. `Admissible.infix_of`, `Side.inherit_cyclic`, `Plane.restrict_face`, `PartialShape.restrict_side` per i singoli tratti.

### Chains and Series Composition — `sec:4.2`

- 4.7 `le:23` (2388) — costo e ottimalità combinatori provati, `Chain.le_23_cost`, `Chain.le_23_short_optimum`, `Chain.entry_none`, `Chain.entry_some`, `Chain.words_count`. `SPQR.Meter.le_23_time` prova il limite costante uniforme nel modello a eventi. `Q.table`, `Q.connected` per l'arco reale con lati orientati, inclusi i costi senza limite a priori sulle pieghe. `Chain.Path.Lists.expose`, `.realize`, `Chain.Path.table` collegano le assegnazioni di catena ai piani effettivi. `Chain.recognize` e `.realize_on` per il caso di piano regolare senza facce interne. `Chain.Path.read_paint` e `Chain.Path.Lists.render` costruiscono la catena orientata in modo eseguibile e verificano stato e numero di pieghe.

- 4.8 `le:24` (2415) — `PortRecord.Compatible.junction`, `.Junction.unique`, `Series.Gluing.combined`, `.cost`, `.state`, `.follows`, `Series.forward`, `Series.Cut.backward`, `Series.le_24`. Equivalenza a ogni costo sui tagli di incidenza. `Recover.series` estrae direttamente il testimone per le istruzioni S. `SPQR.Cuts.free_end`, `.middle`, `.series`, `.Cycle3.basic` per le istruzioni dedotte dal triangolo S.

- 4.9 `co:series` (2533) — `Table.join_exact`, `.join_witness`, `Series.testPair_iff`, `.compute_exact`, `.absent`, `.co_series`, `Enumeration.series_exact`, `Series.series_minimum` dimostrano la ricorrenza per famiglie indipendenti di figli, con enumerazione eseguibile. `SPQR.Meter.gate_out` e `.gate_bound` per i passi della porta.

### Parallel Composition — `sec:4.3`

- 4.10 `le:25` (2671) — `Parallel.forward`, `.Cut.backward`, `.le_25`, `.le_25_orders`, `.compute_exact`, `.parallel_minimum`, `.tests_bound`. Due ordini e minimo a ogni costo sui tagli di incidenza. `Recover.both` costruisce la rappresentazione selezionata dalle istruzioni P₂. `SPQR.Cuts.pair` e `.both` per i blocchi di incidenza.

- 4.11 `le:26` (2834) — `Triple.forward`, `.factor_iff`, `.assemble`, `.le_26_ordered`, `.le_26`, `.compute_exact`. Provati entrambi i versi per i sei ordini sui tagli di incidenza. `Triple.Accepted.factorData`, `Triple.assembleData` e `Recover.six` per la ricostruzione delle istruzioni P₃. `SPQR.Cuts.trio`, `.six`, `.small` e `.parallel` ricavano tutte le istruzioni P dal fascio di archi e dal limite di grado.

- 4.12 `co:parallel` (2908) — `Parallel.parallel_minimum`, `Triple.triple_minimum`, `Region.both_min`, `Region.six_min` provano i minimi nelle famiglie di tagli. `Parallel.tests_bound` e `Triple.tests_bound` contano le combinazioni. `SPQR.Meter.gate_bound` e `.rule_bound` per le operazioni delle porte.

### Algorithm and Proof of Theorem 1.2 — `sec:4.5`

- 4.13 `le:all-tables` (3005) — `SPQR.Instructions.owns`, `.computed`, `.le_all_tables`, `.two_pass_costs` provano proprietà degli archi e calcolo eseguibile dei minimi per istruzioni locali Q, S, P₂, P₃ ricavando i messaggi dai figli, in ≤ 2(nodi−1) scritture. Ogni messaggio include due ordini dei poli. `Plan.witness` e `Plan.infeasible` identificano la semantica dei minimi. La copertura è ricondotta al risultato citato sugli ordini dei vertici. `SPQR.Instructions.node_bound`, `.linear_writes`, `.array_size`, `.entry_bound` e `.linear_passes` per il numero dei nodi, delle righe, degli accessi in scrittura e dei tentativi di chiusura. `SPQR.Instructions.recover` calcola il testimone per ogni voce finita della modalità esatta. `Price.rows`, `SPQR.Instructions.row_price` provano i limiti numerici per entrambe le modalità. `SPQR.Meter.solve_out`, `SPQR.Instructions.linear_events`, `.indexed_work`, `.indexed_two_passes` includono il conteggio delle offerte, dei test e delle chiamate di enumerazione. `SPQR.Instructions.dfs_linear`, `.compact_correct`, `.compact_scans`, `SPQR.Cuts.linear`, `.table_eq` aggiungono visita, indirizzamento locale, scansioni dei poli e selezione delle tuple ottime in modalità esatta. `SPQR.Cuts.machine_bounds`, `.Setup.scans_le`, `.Setup.records_le` e `External.node_program` per la preparazione e l'uscita.

- 4.14 `le:27` (3086) — `Plane.Removal.closure_iff`, `.insert_valid`, `.read_back`, `.le_27` per ogni costo, in entrambe le direzioni su rotazioni fissate, orientando il dart esterno. `Plan.insert_embedding`, `Plan.remove` e `Recover.closeEdge` per il passaggio alle rotazioni prodotte da un albero serie-parallelo.

- 4.15 `co:closure` (3097) — `Plane.Removal.test_iff`, `.scan_size`, `.scan_iff`, `.sparse_correct`, `.co_closure`, `.dominance_closure`, `.interchange`. Correttezza e dominio costante delle scansioni su dati sintetici per gli angoli e i summary. `Plane.Removal.winner`, `.edgeBack`, `.projectBack`, `.winning_test`, `Recover.closeEdge` ricostruiscono la soluzione dalle tabelle. `Plane.Removal.edgeLookup_correct` calcola la tabella completa dell'arco reale. `Plane.Removal.projection`, `.request_states`, `.close_congr`, `.family_closure` per la proiezione sui due versi e il minimo a partire da tabelle di stati. `SPQR.Meter.Closing.select_out`, `.select_bound`, `SPQR.Meter.rootScan_linear` e `Recover.Compact.Certificate.debit_le` per la selezione del testimone.

## §5 General Biconnected Graphs

### Three Caps and Compatibility — `sec:5.compatibility`

- 5.1 `le:three-cap-root` (3278) — `ThreeCaps.root_dart`, `Plane.Removal.three_cap_restriction`, `SPQR.Rotations.le_three_cap_root`, `.descendant`, `SPQR.Descent.small` dimostrano l'esistenza di una radice esterna e delle restrizioni effettive per ogni discendente insieme al limite per ogni sequenza di tagli. Usa gli ordini ciclici SPQR alle radici, dati di incidenza e tutti i dart di partenza.

- 5.2 `le:compat-substitution` (3434) — provato in GeneralBiconnected.Compatibility, `Compatibility.compat_substitution_linear` e `Compatibility.compat_substitution_cyclic`, `Dominates.refl`, `Dominates.trans`.

- 5.3 `le:closed-transitions` (3523) — `Table.witness`, `Table.scan_correct`, `State.dominance_idempotent`, `Enumeration.relax_correct`, `Series.Accepted.improve`, `Parallel.Accepted.improve`, `Triple.Accepted.improve`, `Table.series_closed`, `.parallel_closed`, `.triple_closed`. Risultati per le transizioni eseguibili sugli stati a ordine fissato, inclusi port record e tre cap. `Plane.Removal.projection` per la chiusura. `Table.both_closed`, `.six_closed`, `Plan.closed`, `Rows.keys`, `.size` dimostrano la ricorrenza con tutti gli ordini e la restrizione effettiva del dominio dei messaggi. `Recover.Dominance.finish`, `.series`, `.both`, `.six`, `SPQR.Gate.retrieve` ricostruiscono una risposta concreta, anche quando lo stato ottenuto è strettamente migliore.

### Gadgets — `sec:5.lenses`

- 5.4 `obs:forced-sectors` (3541) — `Lens.forced_sectors`, `Lens.RStar.obs_forced_sectors` ricavano il vincolo dai dati dello scheletro e dall'unicità del sottoalbero contenente il dart.

- 5.5 `le:intrinsic-lens` (3631) — `Lens.intrinsic_lens`, `.lens_output`, `.ListedShape.retype`, `.move_plane` su scheletro R, forma parziale e facce regolari. `Lens.Boundary.bad_exists`, `.begin_walk`, `.Sweep.stem` estraggono i tratti di catena. `Lens.Embedding.reach` ed `.equal_min` verificano mosse e riflessione sui grafi a incidenze assegnate.

- 5.6 `le:lens-gadgets` (3969) — `Chain.Gadget.le_lens_gadgets_chain`, `Lens.Embedding.exact_lens`, `.lens_gadgets`, `.lens_gadgets_ports`, `.collapse`, `.restore` per il minimo senza cap su tutte le rotazioni a incidenza fissata e il trasporto dei registri. `Lens.Embedding.table_eq`, `.compute_offset`, `.restore_from_table` recuperano l'offset dalle tabelle. `Oracle.LensCells.Located.from_flow`, `.restore` e `Oracle.LensCells.Occurs.compress` danno i due versi per una lente collocata. `Oracle.ChainCells.Located.to_shape`, `.Occurs.from_shape`, `.dominance` verificano lettura e riscrittura della catena. `Oracle.LensCells.Rotation.cycle`, `.left_walk`, `.right_walk` e `.reverse_excluded` verificano l'orientamento corretto. `PortRecord.complete_lens` permette l'ordine effettivo dei dart esterni. `Lens.Embedding.retrieve` recupera dal messaggio un testimone della lente con le uscite effettive.

### Query-Networks — `sec:5.oracle`

#### Choosing the Frozen Children — `sec:oracle-children`

- 5.7 `le:frozen-word-length` (4221) — `Frozen.le_frozen_word_length` dà le lunghezze massime delle parole minime dei due lati. Per il tipo I il limite è nove, per O è sei.

#### Constructing the Query-Network — `sec:oracle-network`

- 5.8 `le:terminal-requirements` (4990) — `PathFlow.le_terminal_requirements`, `PathFlow.Feasible.caps_le` e `PathFlow.masked_iff` per gli estremi e il vincolo di cammino.
- 5.9 `co:query-network` (5218) — `Oracle.Layout.co_query_network` e `.co_query_network_rows` danno la corrispondenza fra rotazioni e flussi interi. `Common.Choice.Index.RealizesTurns.cancelled` conserva la fattibilità e verifica il costo dopo la cancellazione.

#### Correctness and Optimality — `sec:oracle-correctness`

- 5.10 `le:compatible-R-oracle` (5241) — `SPQR.Rotations.Setup.le_compatible_R_oracle` verifica il minimo di dominanza per il messaggio calcolato e il tempo m^(4+o(1)). `SPQR.Rotations.Setup.answer` caratterizza i testimoni ottimi. `SPQR.Rotations.direct_generate`, `.compact_cache` e `.Setup.direct_located` giustificano le dimensioni e la posizione delle scelte. `Oracle.Layout.Indexed.direct` effettua la riduzione per una scelta, `Common.Choice.DirectAnswer.witness` restituisce un flusso minimizzante nel caso finito.

### Proof of Theorem 1.3 — `sec:5.direct`

[DirectEmbedding.lean](ConvexOrthogonal/External/DirectEmbedding.lean) parte dai cicli della decomposizione originale. `SPQR.Mixed.Independent.solve_pass` somma le durate delle chiamate relative ai messaggi effettivamente letti. `SPQR.Mixed.Machine.direct_total` dà la stima uniforme in funzione di n. L’enunciato finale usa un solo ordine di visita per conteggio, tabelle, chiusura e minimo.

## §6 Conclusion

- 6.1 `th:internal-faces-fixed` (5303) — `Plane.Report.th_fixed_files` e `.th_fixed_files_expected` per i due tempi uniformi con indicizzazione, albero DFS, file del risolutore e dell'arrotondamento, emissione di settori e pieghe. `Plane.Report.generated` per la decisione, l'ottimalità e il limite 33.540n nel modello a record con identificatori d'ingresso. Ipotesi esterne e misurabilità esplicite. `Layout.contracted_iff`, `Plane.internal_iff`, `.internal_feasible`, `.internal_budget`, `.th_internal_faces_fixed`, `.internal_caps`, `.bend_gap`. `Layout.Index.inner_feasible_iff`, `.inner_attainable_iff`, `Plane.th_internal_tree`, `.inner_tree_size` per la rete contratta. `Plane.inner_spherical`, `.th_internal_fractional`, `External.th_internal_fractional` includono planarità combinatoria, decisione e ottimalità tramite flussi reali e trasferimento condizionato ai risultati geometrici. `Plane.inner_simple_spherical`, `.inner_solver_data`, `.th_internal_invocation`, `.th_internal_deterministic`, `.th_internal_randomized` per i tempi con le stesse condizioni di th:1. `Plane.prepared_trees` e `Plane.Report.th_internal_read` per la costruzione dell'albero e l'emissione dei record d'uscita in tempo lineare negli indici.

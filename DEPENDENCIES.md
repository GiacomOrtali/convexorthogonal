# Dipendenze della verifica 40

Lean 4.36.0-rc1 e mathlib alla revisione `aa1c06c5b0d09a94b6f3785865aee1cbe36eb5de` sono fissati da lean-toolchain e lake-manifest.json. [ConvexOrthogonal.lean](ConvexOrthogonal.lean) importa tutti i 781 moduli della verifica.

## Traccia della sezione 5

| Passaggio | File principali in GeneralBiconnected | Risultato |
|---|---|---|
| Parole e rotazioni | DirectQueryCorrect, DirectQueryRows | Limiti 9 e 6, rotazioni ammissibili, costo dopo cancellazione |
| Dimensioni | DirectQueryData, DirectQuerySymbolic, DirectGenerate, DirectMenu | Dimensioni lineari per le scelte generate e dati numerici limitati |
| Minimo intero | DirectFlowComponents, DirectFlow, DirectFlowSolver | Bilanci per componente, richieste fattibili del §3.4, ricomposizione e rifiuto |
| Prezzi e testimoni | DirectQueryValue, DirectQuerySolver, DirectQueryTime | Lettura dell'ottimo e tempo della stessa chiamata |
| Tabelle | DirectLocation, DirectRuns, DirectScan, DirectPass, DirectOracle | Ordini, scelte, costo delle chiamate e minimo di dominanza |
| Tempi | DirectCount, DirectCountTotal, DirectCountFast, DirectCountCosts, DirectCountExecuted, DirectCountJobs, DirectCountTable | Conteggi e stime uniformi per tabella e per grafo |

[DirectEmbedding](ConvexOrthogonal/External/DirectEmbedding.lean) collega il risultato a [FanSymbolic](ConvexOrthogonal/External/FanSymbolic.lean), [RotationCost](ConvexOrthogonal/External/RotationCost.lean), MixedOptimize e MixedCacheSpace. [LABELS.md](LABELS.md) mappa i risultati e [DECLARATIONS.md](DECLARATIONS.md) permette di seguire i singoli nomi.

Il codice per le reti condivise, le basi e il risolutore HKRS della vecchia sezione 5 è escluso dai sorgenti attivi. Restano i lemmi generici sui flussi importati dal §3, fra cui Repair, RepairRun e LocalRepair. Nessuna chiamata del nuovo algoritmo usa una soluzione della richiesta precedente. Alcuni commenti dei moduli conservati riportano la numerazione della versione precedente. L’indice corrente è [INDEX.md](INDEX.md).

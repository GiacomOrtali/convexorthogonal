# Convex Orthogonal · Lean 4

La verifica 40 segue il nuovo §5 del paper. [Apri il Teorema 1.3](ConvexOrthogonal/External/DirectEmbedding.lean) o [il lemma per una tabella R](ConvexOrthogonal/GeneralBiconnected/DirectOracle.lean).

| Risultato | Limite deterministico nel modello di scansione |
|---|---|
| Una scelta su uno scheletro di m archi | m^(1+o(1)) |
| Una tabella con riferimento fissato | m^(4+o(1)) |
| Tutti gli embedding di un grafo di n vertici | n^(5+o(1)) |

Ogni scelta genera una richiesta indipendente. Si verificano i bilanci per componente debolmente connessa e si usa il risolutore del §3.4. La verifica del §5 non richiede un vincolo di spazio.

- [LABELS.md](LABELS.md) collega i 41 enunciati numerati alle dichiarazioni Lean.
- [INDEX.md](INDEX.md) segue le sezioni del testo.
- [ASSUMPTIONS.md](ASSUMPTIONS.md) specifica le ipotesi e le differenze di implementazione.
- [DEPENDENCIES.md](DEPENDENCIES.md) descrive i moduli della nuova dimostrazione.
- [PROGRESS.md](PROGRESS.md) riporta i risultati dei controlli.
- [POSSIBLE_ISSUES.md](POSSIBLE_ISSUES.md) registra i controlli critici.
- [DECLARATIONS.md](DECLARATIONS.md) elenca le dichiarazioni controllate per nome.

## Riproduzione

Dalla cartella del progetto, con le dipendenze del manifest disponibili, eseguire in PowerShell

```powershell
lake build
lake env lean Audit.lean
```

Per una nuova estrazione, `lake exe cache get` consente di ottenere i file compilati di mathlib. L’audit ricrea gli indici LABELS.md e DECLARATIONS.md. L’archivio contiene i sorgenti, il manifest e i log, senza la cache .lake o le versioni storiche.

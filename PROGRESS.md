# Verifica 40 · Sezione 5

La release `v1.0-arxiv` si riferisce al manoscritto arXiv `main.tex` con SHA-256 `1C9134E1DBF29BBC3808E9845CA227753CBD56CBCEDD9660DB140E839B33B384`. I 41 enunciati coincidono con quelli della verifica 40. Le righe di riferimento sono state aggiornate e il progetto è stato ricompilato e verificato.

## Controlli completati

- Lean 4.36.0-rc1 ha compilato i 781 moduli con `lake build`. Vedere [Build.log](Build.log).
- [Audit.lean](Audit.lean) ha eseguito 1.751 controlli `#print axioms` e ha ispezionato 17.109 dichiarazioni, comprese quelle generate. Sono ammessi solo propext, Classical.choice e Quot.sound. Vedere [Audit.log](Audit.log).
- I 41 label di definizioni, lemmi, osservazioni, corollari e teoremi sono collegati a nomi controllati. L’indice esclude i tre label eliminati dal testo.
- Il lemma 5.7 prova i limiti 9 e 6 per le parole congelate. Il corollario 5.9 verifica le assegnazioni di rotazioni e il costo. Il lemma 5.10 combina il valore di dominanza con il limite m^(4+o(1)). Il Teorema 1.3 conclude n^(5+o(1)) per le due visite e la chiusura nel modello specificato.

## Portata

Il risultato è condizionato ai dati e ai risultati esterni descritti in [ASSUMPTIONS.md](ASSUMPTIONS.md). Si contano le scansioni e si parametrizza il lavoro lineare locale e finale. È dimostrata l’ottimalità della rappresentazione ricostruita. La versione Lean calcola entrambi gli orientamenti, con un fattore costante già incluso. Non è formalizzata la copia mediante un bit della versione ottimizzata. Non sono obiettivi di questa revisione il limite di memoria e l’alternativa con cammini minimi successivi.

## Ripresa

Il tag `v1.0-arxiv` identifica la versione del codice associata al manoscritto. Il branch `old` conserva la versione GitHub precedente. Per confrontare una revisione successiva partire dai label in [LABELS.md](LABELS.md). Per una verifica a livello di RAM servirebbe anzitutto misurare la costruzione dei dati e l’emissione finale invece di applicare una tariffa per scansione.

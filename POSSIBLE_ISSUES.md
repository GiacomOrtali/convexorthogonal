# Verifiche critiche

## Sezione 5 nella verifica 40

L’esponente del tempo è 5+o(1). I limiti per ogni ε positivo non forniscono in generale un limite O(n^5) con costante fissa.

Il modello di flusso mantiene posizioni piatte neutre e permette capacità radiale due anche per i cicli. Il paper omette il riempimento e usa capacità uno sui cicli. `Oracle.Layout.co_query_network_rows` verifica l’equivalenza delle rotazioni realizzabili e dei costi dopo cancellazione con le equazioni del paper quando entrambi i cammini contengono una giunzione e non ci sono facce inattive. Il lemma `hasJoins_of_paths` riduce la prima condizione alla lunghezza dei cammini. Il corollario generale sulla rete compilata e il calcolo del minimo non richiedono queste due condizioni supplementari.

I limiti del modello di scansione e la scelta di calcolare entrambi gli orientamenti sono descritti in [ASSUMPTIONS.md](ASSUMPTIONS.md).

## Controlli precedenti

Nessun controesempio confermato nei risultati completati. Per le:terminal-requirements l'ipotesi h ≥ 1 è essenziale e compare nel testo. Con zero angoli e richiesta FT di tipo I, la parola vuota domina FT ma non può smaltire una differenza di bit. Per un solo angolo si applicano entrambe le correzioni. Per le:compat-substitution il caso delicato di cancellazione è coperto anche quando i due vicini ciclici coincidono.

## Bilancio di un polo di lente non congelata

Nel paragrafo Angular Arcs and Vertex Balances distinguere un settore forzato dal grado e un settore prescritto eliminato dalla rete. Se il polo di una lente ha due dart propri e grado totale quattro, il settore interno ha rotazione +1. Con tre rotazioni +1 trasferite, il residuo in u_w è 4 − 3 = 1. Se si disattiva anche l'arco interno senza trasferire il quarto contributo, il residuo non può essere smaltito. La figura sugli angoli e il testo sulla rete comune alla riga 5397 suggeriscono di lasciare l'arco attivo per il gadget non congelato. In alternativa occorre trasferire anche quel contributo. È una cautela per l'implementazione, non un controesempio al lemma.

## Controlli esplorativi

Nella revisione delle lenti, l'esame dei piccoli grafi semplici di Graph Atlas fino a sette vertici con le condizioni di grado e biconnessione dopo aggiunta del lato fra i poli non ha evidenziato eccezioni al comportamento dei due tratti iniziali dai poli di grado uno. La verifica è esplorativa, esclude in particolare i multigrafi e non è usata come dimostrazione. La classificazione locale Lean non dimostra l'estensione delle mosse a tutto il grafo.

## Scelte discrete al nodo R

Nella scelta dei figli congelati la condizione sul cap riguarda lo stato richiesto al figlio. Applicare lo stesso filtro allo stato effettivamente restituito per dominanza potrebbe eliminare soluzioni valide. Batch.Selects.equivalent prova l'equivalenza con la scansione più ampia sotto la condizione di identificazione di C, applicando il filtro prima della chiamata.

Le liste degli stessi blocchi possono essere scritte con punti di partenza diversi. Per le catene Surface.standardize passa al rappresentante canonico e il risultato per i costi resta sugli ordini di partenza. Per i registri dei figli congelati, Oracle.Wiring.Front.check_ok e SPQR.Mixed.Template.Prepared.Lists.verified trattano ora il confronto dei segnali per le disposizioni che superano il test. La costruzione usata nella versione corrente è documentata in DirectGenerate. Si tratta di obblighi della formalizzazione, non di controesempi.

## Facce vuote nel modello delle lenti

Difetto della formalizzazione fino alla verifica 24. Il test numerico della formula di Eulero per le rotazioni di una lente ammetteva liste vuote tra le facce interne. Una lista vuota non aggiunge dart e soddisfa vacuamente le condizioni di semplicità e di successore. Il test poteva quindi ammettere una rotazione con un numero insufficiente di vere facce, rendendo eccessiva l'ipotesi Region.Includes. La correzione della verifica 25 richiede esplicitamente la non vacuità in Region.Marking. Si deduce da PartialShape.internal, perché una lista vuota ha rotazione zero e una faccia interna deve avere rotazione quattro. Non si perdono rappresentazioni parziali.

Il controesempio di controllo in EmptyFaceCounterexample usa il cubo privato di un arco, con 8 vertici e 11 archi. Il sistema spurio G ha tre cicli facciali effettivi e due liste vuote aggiunte. Il sistema H dà un vero embedding sferico sulla stessa incidenza. I teoremi spherical, old_checks, rejected e no_cut controllano l'esempio, la precedente ammissibilità, l'esclusione dopo la correzione e l'impossibilità di una corrispondenza SameCut con un grafo privo di facce fittizie. Il difetto riguarda il modello delle liste, non l'argomento del paper.

## Verso fisico di una lente

Correzione nella verifica 26. Con il vertice x del lato destro associato ad a, e y del lato sinistro associato a b, il tratto da U a V attraverso x va percorso da V a U nel quadrilatero interno. La vecchia lista [w,a,z,b] è stata sostituita da [w,b,z,a]. I quattro angoli del quadrilatero sono tutti retti, quindi il calcolo delle rotazioni dava comunque 4. Per la corrispondenza con i cicli fisici serve invece proprio l'ordine opposto a quello dei due cammini visibili. Il modulo LensOrientation dimostra il ciclo corretto e i due cammini. Rotation.reverse_excluded esclude esplicitamente la vecchia convenzione per stelle con dart distinti. Errore della trascrizione Lean.

## Righe dei due poli di riferimento

Correzione nella verifica 27. Il vincolo precedente sulle righe dei poli era troppo restrittivo per confrontare la stella fisica con la sua rappresentazione compressa. Ora Oracle.Wiring.Balances confronta le somme dei settori prescritti e la permutazione delle celle libere. Balances.aggregate e hidden_split verificano il passaggio al bilancio di quattro. Front.Full.plan considera anche le due stelle reali dei poli, con il contributo esterno di ciascuna. PortRecord.exterior_sum ricava il totale dalla lista degli angoli del registro. Nessun controesempio al risultato del paper è stato individuato.

## Stato dei poli nella restrizione

Nella verifica 29, Rotations.le_22 richiede un testimone HasState del genitore. In de:19 non si esige l'estendibilità al grafo originario. Uno stato ai poli registra anche il numero di dart esterni e richiede che gli angoli disponibili li possano ospitare. Non si può invocare direttamente la precedente dimostrazione per tutte le rappresentazioni di de:19. La differenza riguarda la generalità dell'enunciato formalizzato. La dimostrazione della proprietà dei tre cap parte invece da un oggetto completo e costruisce gli stati necessari. L'obbligo residuo per le:22 è rifare il taglio calcolando gli angoli esposti direttamente dalla somma degli angoli conservati. Il vecchio risultato Rotations.positions riguardava i supporti comuni ed è conservato nella verifica 39.

Risolto nella verifica 30 con TrimBranch e TrimOrders. L'angolo nel disco estratto è 4 meno la somma sulla coda del blocco. Il blocco è senza ripetizioni, si trova in una singola stella del genitore e il suo primo angolo è positivo. La somma sulla coda è quindi al più 3. Questo è sufficiente e copre anche il caso in cui non esista uno stato del genitore.

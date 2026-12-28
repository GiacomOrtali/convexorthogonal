# Ipotesi e portata della verifica 40

La dimostrazione di riferimento per la sezione 5 è [External.th_general_variable_embedding](ConvexOrthogonal/External/DirectEmbedding.lean). Tutte le ipotesi relative alla letteratura sono parametri espliciti. L’audit controlla anche le dichiarazioni generate e ammette solo `propext`, `Classical.choice` e `Quot.sound`. Questo controllo non dimostra i risultati esterni.

## Rappresentazioni e geometria

Un embedding fissato fornisce le liste dei dart ai vertici e lungo le facce. Per ciascun arco si sceglie come verso false quello con una faccia interna a destra. Se entrambi i lati sono interni, si può scegliere uno qualunque dei due. Plane.Incidences elenca i fatti di incidenza necessari alle prove. Non certifica la planarità di una lista arbitraria. Per grafi con archi paralleli identificare gli archi con identificatori distinti. Un vertice di grado uno non è ammesso in questo modello di §3.

La condizione Plane.Convex applica direttamente le seguenti caratterizzazioni. La realizzabilità geometrica è un'ipotesi esplicita solo nei risultati di trasferimento.

- le:tamassia, ref2. R. Tamassia, [On Embedding a Graph in the Grid with the Minimum Number of Bends](https://doi.org/10.1137/0216030), 1987. A embedding piano fissato l'assegnazione coerente di settori e pieghe è realizzabile se e solo se i settori sommano a quattro ad ogni vertice e le rotazioni sono quattro per ogni faccia interna e meno quattro per quella esterna.
- le:convex. J.-R. Sack, Rectilinear Computational Geometry, 1984, Remark 3.1, Corollary 3.3, Theorem 3.2. Per un poligono ortogonale semplice la convessità ortogonale equivale all'assenza di due angoli riflessi consecutivi, ignorando i piatti. Vedere anche [Chang e Yen, ref5](https://doi.org/10.1016/j.comgeo.2017.01.003). Sul contorno esterno i segni sono opposti.

External/Whitney.lean usa H. Whitney, Congruent graphs and the connectivity of graphs, American Journal of Mathematics 54 (1932), pp. 150–168, e il riferimento ref1. L'unicità a meno di riflessione è richiesta sul grafo semplice triconnesso. DeleteCopies e FaceBoundaries esprimono le proprietà standard della soppressione di copie nell'embedding e della semplicità dei contorni. Il riordino delle copie è oggetto di dimostrazione.

External.BiconnectedBoundaries esplicita il risultato standard sulle facce semplici già richiamato nel §2 e usato nelle sezioni 3 e 4 di main.tex, ref1, G. Di Battista, P. Eades, R. Tamassia, I. G. Tollis, Graph Drawing, Prentice Hall, 1999. L'enunciato richiede almeno tre vertici, cammini dopo la rimozione di ogni insieme di al più un vertice, incidenze senza cappi e un embedding sferico a rotazioni assegnate. Non richiede triconnessione. È un parametro dei teoremi, come External.FaceBoundaries che usa il caso triconnesso.

## Decomposizione e ordini

Si parte da un grafo indicizzato con incidenze e dati SPQR. I dati comprendono cicli S, scheletri etichettati con i loro poli, la famiglia degli archi reali, vincoli di normalizzazione e, per i nodi R, l'embedding triconnesso. Si richiedono elenchi completi senza duplicati e grado massimo quattro. La costruzione di questi dati a partire da un file di soli archi resta esterna. Il raffinamento dei cicli, le due visite, le tabelle e la chiusura sono oggetto delle dimostrazioni.

I riferimenti di `le:spqr` sono Angelini, Bläsius e Rutter (ref12), Gutwenger e Mutzel (ref13) e Didimo et al. (planeSPtest). [MixedOrders](ConvexOrthogonal/External/MixedOrders.lean) esplicita la copertura degli ordini ciclici ai dart di chiusura. [PertinentOrders](ConvexOrthogonal/External/PertinentOrders.lean) riguarda le rotazioni di un sottografo con i due poli e il taglio esterno marcati. [SPQR](ConvexOrthogonal/External/SPQR.lean) contiene le interfacce di decomposizione. Le assunzioni sugli ordini escludono prezzi, scelte di stati e ottimalità.

## Flussi e arrotondamento

- `VanDenBrand` (vdbrand, FOCS 2023) fornisce un ottimo esatto per una richiesta ammissibile con dati interi di taglia polinomiale, con un limite deterministico quasi lineare uniforme.
- `KangPayor` (rounding, *Flow Rounding*) fornisce la conversione ammissibile a flusso intero senza aumento di costo e il relativo limite temporale. Si contabilizza l’arrotondamento anche quando il risultato è già intero.
- Le versioni randomizzate dei §§3 e 6 mantengono le ipotesi su Dong et al. (dong, SODA 2022), sul tempo in attesa e sulla misurabilità. Il §5 usa solo l’algoritmo deterministico.

[DirectFlowComponents](ConvexOrthogonal/GeneralBiconnected/DirectFlowComponents.lean) scompone il grafo per raggiungibilità non orientata e prova l’additività del costo. [DirectFlow](ConvexOrthogonal/GeneralBiconnected/DirectFlow.lean) verifica le ipotesi sulle richieste, con suddivisioni per gestire anche cappi e archi paralleli. La capacità artificiale deriva dalla somma delle offerte positive e la penalità supera il costo possibile sugli archi originari. [DirectFlowSolver](ConvexOrthogonal/GeneralBiconnected/DirectFlowSolver.lean) rifiuta i bilanci incompatibili e ricompone le risposte intere. Non assume la risolvibilità della rete originaria.

## Modello di costo del §5

Per ogni ε positivo esiste una costante indipendente da grafo, scheletro, messaggi e dimensione. La stima è O(m^(4+ε)) per tabella e O(n^(5+ε)) in totale. Include i tentativi scartati. La costante può dipendere da ε e dai costi unitari. Non si può porre ε uguale a zero in questi enunciati.

La durata di ciascun risolutore e dell’arrotondamento entra nelle somme delle esecuzioni. Il modello addebita scansioni lineari delle incidenze e dei dati ausiliari. `Metering.solve_linear` copre le operazioni sulle tabelle e le prove di chiusura. Il parametro naturale `extra` consente di addebitare un numero costante di scansioni per tentativo e il lavoro lineare finale, compresa la lettura dei testimoni. La costruzione delle componenti, l’emissione dell’intera rete e la ricostruzione finale non hanno un conteggio verificato istruzione per istruzione su RAM. Il teorema riguarda un modello di costo e la semantica matematica della ricostruzione. Non certifica il tempo di esecuzione del codice Lean compilato.

L’implementazione formale visita entrambi gli orientamenti del nodo R. Il conteggio tiene conto dei due rami. Il paper evita una visita copiando le risposte riflesse e propagando un bit in ricostruzione. Questa ottimizzazione non è necessaria per l’esponente provato e non è formalizzata come procedura di copia. Non si impone un limite di spazio. Il metodo alternativo con cammini minimi successivi della nota finale non fa parte del teorema verificato.

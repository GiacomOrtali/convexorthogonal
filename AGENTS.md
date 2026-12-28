# Istruzioni per l'agente

Progetto Lean 4 + Mathlib (formalizzazione di disegni ortogonali convessi).

## Come compilare
- `source ~/.elan/env` se `lake` non è nel PATH.
- `lake build` compila tutto; `lake env lean ConvexOrthogonal/GeneralBiconnected/DirectOracle.lean` compila un solo file.

## Ciclo di lavoro obbligatorio
Ripeti finché la compilazione non dà errori:
1. compila;
2. leggi TUTTI gli errori;
3. correggi le dimostrazioni;
4. ricompila.
Gli avvisi del linter (argomenti di simp inutilizzati, variabili non usate, nomi deprecati) si possono lasciare.

## Regole
- Vietati `sorry`, `admit`, `axiom`, `native_decide`. Alla fine verifica con `lake env lean Audit.lean` e con un controllo dei sorgenti in `ConvexOrthogonal/` che non ce ne siano. L’audit controlla anche le dipendenze delle dichiarazioni generate.
- NON cambiare gli enunciati dei teoremi principali né le definizioni, salvo che il compito lo chieda esplicitamente. Puoi aggiungere o cambiare lemmi ausiliari.
- Se un nome di lemma Mathlib non esiste, cercalo con `grep -rn` in `.lake/packages/mathlib/Mathlib/` oppure dimostra tu il fatto.
- Alla fine riporta: l'esito di `lake build`, l'elenco dei teoremi principali e il risultato del controllo su sorry/admit/axiom.

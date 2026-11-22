# ADR 0007 — API de execução Haskell (F4)

- **Status:** aceita (F4, 2026-11-22)
- **Refina:** fase F4 do PLANO e marco M1

## Contexto

A F3 entregou o interpretador e o type checker extraídos do Rocq. O motor PBT (F8), a CLI (F10)
e os testes precisam de uma API Haskell estável, que esconda os detalhes da extração e preserve
as garantias provadas. O critério de pronto da F4 é "testes unitários Adoption/MyToken passam".
O Adoption original usa `address[16]` e devolve um array em memory, recursos que ficam para a
F3b.

## Decisão

1. **Camadas.**
   - `SolPbt.Core.Interp` reexporta o código extraído (sintaxe anotada, `interpTx`, `typecheck`,
     leitura de storage).
   - `SolPbt.Core.World` é a API de execução.
   - `SolPbt.Core.Build` reúne construtores para escrever programas na sintaxe anotada até
     existirem o parser (F7) e a EDSL (F5).
   - `SolPbt.Core.Examples` tem os exemplos.
   - Fora de `solpbt-core`, só `World`, `Build` e `Examples` devem ser usados.
2. **Um mundo só existe para programas bem tipados.** `newWorld` passa o programa pelo type
   checker extraído e, se ele for rejeitado, localiza a declaração com as checagens por
   declaração. Com isso, as hipóteses dos teoremas valem por construção:
   - o estado só muda pela API, e o mundo vazio é bem formado, então T3 garante que o
     interpretador nunca fica preso. Se ficar, é um bug na base de confiança, e a exceção
     `InterpreterStuck` é lançada;
   - T5 garante que `Reverted`, `Invalid` e `OutOfFuel` devolvem o mundo inalterado. Para
     `OutOfFuel`, a API descarta o estado.
3. **Resultado.** `Outcome = Success [Value] | Reverted Revert | Invalid | OutOfFuel`, com
   `Revert = RevertEmpty | RevertError String | RevertPanic Integer`.
4. **Endereços.** A derivação real de endereços não é modelada. `deployAt` recebe o endereço;
   `deploy` usa o próximo endereço livre a partir de `0xC0000000`.
5. **Bloco e fuel.** O mundo guarda o bloco corrente (`warp`, `roll`, `setPrevrandao`) e o fuel
   por transação (padrão 10⁶, ajustável com `withFuel`).
6. **Observação do estado.**
   - `getter` executa o getter público sem alterar o estado.
   - `readVar` lê o storage diretamente, com qualquer visibilidade, para propriedades escritas
     em Haskell.
   - `externalInterface` lista funções e getters com os tipos dos parâmetros e retornos e a
     mutabilidade, para os geradores da F8.
7. **Exemplos do M1.** `examples/AdoptionM1.sol` troca o array por um mapeamento e omite
   `getAdopters`; `examples/MyTokenM1.sol` vem da F3. Os resultados que os testes Haskell
   esperam estão confirmados no EVM, com os dois geradores, em
   `tests/semantica/test/ExamplesM1.t.sol`. É um teste diferencial feito à mão, antecipando a
   F9.
8. **Benchmark do checkpoint** (ADR 0003) em `hs/solpbt-core/bench/`. Roda no CI só como
   indicação; o resultado preliminar está anexado ao ADR 0003.

## Consequências

- A F8 escreve o motor PBT sobre `World`: geradores a partir de `externalInterface`, sequências
  com `runSequence`, propriedades com `getter`/`readVar`.
- Quando a F3b acrescentar recursos (ether, eventos), o `World` ganha saldos e log, sem mudar a
  forma da API.

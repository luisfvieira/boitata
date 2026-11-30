# Fatos de execução da semântica

Testes Foundry que confirmam no EVM cada comportamento de execução usado pela semântica do
MiniSol (Parte II de `docs/semantica/minisol.tex`). Eles são o equivalente, para a Fase 2, do
corpus `tests/minisol/` da Fase 1: a especificação cita cada teste pelo nome (por exemplo,
[Storage: `test_danglingAfterPop`]), e `scripts/check-corpus.py` verifica que todo teste citado
existe.

```sh
./run-both.sh          # roda com o gerador legado e com o via-IR
```

Os testes não usam forge-std: `test/Base.sol` declara as poucas cheatcodes necessárias e os
utilitários de verificação de retorno e de dados de revert. Todo fato precisa valer **nos dois
geradores** (princípio P1). Um fato que dependa do gerador é uma divergência e precisa ser
registrado na seção de fidelidade da especificação.

| Arquivo | Assunto |
|---------|---------|
| `Arithmetic.t.sol` | aritmética checked/unchecked, divisão, resto, potência, deslocamentos, conversões, Panic, `b.length` de `bytesM` avalia `b` |
| `Storage.t.sol` | ponteiros pendentes, `push`/`pop`, `delete` com mapeamentos, cópias, limites, getter fora do comprimento |
| `Memory.t.sol` | compartilhamento, cópias storage↔memory, `delete` em memory, valores padrão, alocação, elementos distintos, construtor de struct, retornos em memory, gravação em campos |
| `Abi.t.sol` | valores profundos na fronteira da ABI: validação de cada componente de um argumento, retornos com objetos compartilhados, getter de struct com campo struct, construtor com struct e array |
| `Events.t.sol` | eventos e erros customizados: codificação depois de todos os argumentos, tópico de argumento indexed de tipo referência (diverge entre os geradores), assinatura canônica, structs e arrays em eventos, ordem do log, revert descarta eventos, eventos no construtor |
| `Constants.t.sol` | constantes avaliadas no uso (em `unchecked`, com os tipos da expressão, reverts só ao ler, getter), imutáveis (inicializadores em ordem, várias atribuições no construtor, leitura por funções chamadas por ele) |
| `Modifiers.t.sol` | modificadores: argumentos avaliados na entrada (e lendo retornos), argumentos em memory e storage, locais que sobrevivem ao corpo, `_` num desvio, chamadas internas, aplicação dupla, revert depois do `_`, modificador do construtor depois dos inicializadores |
| `Ether.t.sol` | ether e `payable`: construtor `payable` e saldo nos inicializadores, `msg.value` e saldo durante a chamada, valor rejeitado por função e construtor que não são `payable`, revert devolve o valor, `msg.value` em função interna, saldos de contas e `address(this)` |
| `Control.t.sol` | modificadores e `return`, `require`, dados de revert, laços, ordem de inicialização |
| `Calls.t.sol` | chamadas externas, bubbling, `try`/`catch`, valor, `STATICCALL`, decodificação, despacho, contas sem código, construção, eventos |
| `ExternalCalls.t.sol` | chamadas externas de alto nível (ADR 0018): retornos decodificados com o tipo do chamador (`enc`/`dec`), escritas em modo estático e a ordem do `Panic` de `pop`, modo estático herdado, reentrância, argumentos em memória copiados, despacho por assinatura canônica |
| `Examples.t.sol` | resultados das derivações à mão dos exemplos (Adoption, MyToken, Bank) |
| `ExamplesF3b.t.sol` | resultados que os testes Haskell esperam do interpretador extraído para `ValueTypes` (tipos valor e operadores do primeiro incremento da F3b) `Registry` (arrays, structs e enums em storage, incremento 3a) `Ledger` (memória, incremento 3b), `Payroll` (valores profundos na fronteira da ABI, incremento 3c), `Catalog` (eventos e erros customizados, incremento 4), `FeeVault` (constantes e imutáveis, incremento 5), `Timelock` (modificadores, incremento 6) e `Crowdfund` (ether e `payable`, incremento 7) |
| `Keccak.t.sol` | `keccak256` (ADR 0026): a palavra de 32 bytes de `abi.encode` por tipo (sinal, alinhamento de `bytesM`, literais com o tipo móvel), os tamanhos de `abi.encodePacked` e expressões com tipo nele, e os vetores do Keccak-256 que `coq/Keccak.v` confere |
| `Compound.t.sol` | atribuição composta (ADR 0027): o lado direito antes do lugar (com as duas falhas, a do lado direito), o lugar antes da operação e o índice do lugar avaliado uma vez |
| `ExamplesF11.t.sol` | resultados que os testes Haskell esperam do interpretador extraído para `CoinFlip` (commit-reveal com `keccak256`, F11a) |
| `ExamplesM1.t.sol` | resultados que os testes Haskell da F4 esperam do interpretador extraído para MyTokenM1 e AdoptionM1; contraexemplos que o motor PBT da F8 encontra nas variantes com bugs plantados (`test_m1Bug*`) |

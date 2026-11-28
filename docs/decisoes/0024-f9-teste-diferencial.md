# ADR 0024 — F9: teste diferencial no CI

- **Status:** aceita (F9, 2026-11-28)
- **Refina:** D13 do plano, ADR 0005 (o que o modelo não cobre), ADR 0020 (gerador da EDSL),
  ADR 0023 (exportação para o Foundry)

## Contexto

O princípio P1 promete que o MiniSol tem a semântica do `solc`. Até a F8, essa promessa era
conferida por fatos escritos à mão (`tests/semantica`), pelos testes dos exemplos no EVM e pelos
contraexemplos exportados. A F9 pede um teste diferencial contínuo: programas MiniSol bem
tipados gerados aleatoriamente, o resultado do interpretador transformado em teste Foundry e
`forge test`. O critério de pronto é rodar alguns milhares de programas sem divergência, ou com
as divergências documentadas.

As peças já existiam: o gerador de contratos aleatórios da EDSL (F5), que sempre passam no type
checker; o pretty-printer (F6), cujo Solidity compila; e a exportação estrita do motor PBT (F8),
que compara cada passo com o interpretador.

## Decisão

1. **Exportação de uma sequência qualquer.** `SolPbt.PBT.Foundry.exportReplay` escreve um teste
   que refaz uma sequência de passos no modo estrito e **passa** se o EVM concorda com o
   interpretador em tudo. Em cada chamada ou envio, o teste compara:
   - o sucesso e os dados de retorno ou de revert (como no modo estrito da F8);
   - os logs, com `vm.recordLogs`/`vm.getRecordedLogs`: quantidade, emissor, tópicos e dados.
     O interpretador guarda só o emissor, o evento e os valores (os tópicos não são modelados,
     especificação, "O que o modelo não cobre"); a exportação os calcula pela ABI a partir da
     declaração do evento (`SolPbt.PBT.Abi.eventEncoding`): o primeiro tópico é o keccak256 da
     assinatura canônica, um argumento `indexed` de tipo valor é a palavra, e um de tipo
     referência é o keccak256 da codificação "in place", calculado pelo próprio Solidity.

   No fim, o teste confere os saldos dos atores e dos alvos e lê os getters dos alvos
   (`getterProbes`: cada getter com até 12 combinações de chaves tiradas dos atores, dos alvos,
   de inteiros pequenos e dos usados na sequência), cada leitura como um passo comparado com o
   interpretador. Um experimento confirmou, nos dois geradores, que `vm.getRecordedLogs` não
   inclui os logs de quadros revertidos (inclusive os de um `try` que falhou), como o log do
   interpretador.

   O modo estrito dos contraexemplos da F8 passa a comparar os logs também (os golden de
   `tests/pbt/export` foram regenerados). Correções na exportação que o teste diferencial
   mostrou: um getter não é membro do tipo do contrato (`C.x` não existe; a chamada usa a
   assinatura canônica, inclusive para constantes públicas); um literal hexadecimal de 39 ou
   40 dígitos é lido como literal de endereço, então endereços a partir de 2^152 vão em
   decimal e argumentos `bytesM` vão como `bytesM(hex"...")`.

2. **Sequências sem propriedades.** `SolPbt.PBT.randomSequence` gera uma sequência com os
   geradores das campanhas (chamadas, envios, mudanças do bloco), sem conferir propriedades nem
   parar em falhas. Os passos que esgotam o fuel são descartados (não mudam o mundo, e o
   resultado no EVM dependeria do gás). Os casos usam fuel 20 000, para que laços longos e
   recursões sem fim terminem cedo.

3. **Casos** (`hs/solpbt-difftest`, executável `difftest-gen DIR N SEMENTE [--examples DIR K]`):
   - **programas gerados:** um contrato aleatório da EDSL implantado duas vezes, por atores
     diferentes, para que as chamadas de baixo nível de uma instância alcancem o `fallback` da
     outra;
   - **exemplos:** cada arquivo de `examples/` que o parser lê (o `MyToken.sol` usa `string` e
     fica de fora), com cada contrato implantado com argumentos aleatórios do construtor (até 20
     tentativas) e o atacante gerado (`attackerFor`) dos contratos implantados. Eles trazem o
     que o gerador da EDSL não gera: `payable` e `msg.value`, `receive`, construtores com
     argumentos, imutáveis, interfaces, chamadas entre contratos, reentrância e arrays e structs
     na fronteira da ABI.

   Cada caso tem uma semente própria derivada da semente geral, e os atores começam com
   10^20 wei.

4. **Gerador da EDSL.** Ganhou um `fallback` (não `payable`) em metade dos contratos e
   `block.number`, `block.prevrandao` e `address(this)` nas expressões. As propriedades da F5,
   da F6 e da F7 sobre os contratos gerados continuam valendo.

5. **Divergência encontrada: avaliação das partes de uma divisão.** Na semente 2, o programa
   gerado 997 não compila: `int8 l = 126 * CI / type(int8).max;`, com `CI : int8 = -7`, dá
   "Arithmetic error when computing constant value" no solc, e a elaboração o aceitava. O
   R-CONST-EVAL do ADR 0015 só avaliava uma divisão com os dois operandos formados por
   literais, constantes e operadores. Experimentos com o solc 0.8.39 (52 formas) mostraram a
   regra real: quando o divisor é constante (literais, constantes, operadores, conversões,
   `?:`, `type(T).min/max`, valores de enum), o solc avalia toda subexpressão maximal do
   dividendo formada por literais, constantes e operadores, em qualquer lugar dele (sob
   conversões, `?:`, índices e argumentos de chamadas, ao lado de variáveis); se o dividendo
   inteiro tem valor, avalia também as do divisor. Uma conversão explícita não tem valor nessa
   avaliação, nem uma constante cujo inicializador tem conversão.
   - **Rocq.** `div_ok` (`coq/Elab.v`) ganhou essa regra: `spure` reconhece o divisor
     constante, `seval` avalia uma subexpressão avaliável da forma concreta (erro, sem valor ou
     o valor com o tipo) e `sub_eval` percorre o operando. É uma condição booleana, usada do
     mesmo jeito na relação e na função, então os teoremas não mudam. A elaboração concorda com
     o solc nas 52 formas, exceto `(50 * K) / 2` com `K = int8(3)`, que a primeira parte do
     R-CONST-EVAL já rejeitava.
   - **EDSL.** A conversão do divisor (ADR 0020, item 9) não bastava: o solc avalia o dividendo
     mesmo com o divisor convertido (`126 * CI / int8(1)` é rejeitado). Agora um operador nunca
     fica entre dois operandos avaliáveis: a constante sai convertida para o próprio tipo
     (`126 * int8(CI)`), o que muda o golden do `FeeVault`.
   - **Corpus e EVM.** `type/constant-arith-error-dividend`, `type/constant-arith-error-divisor`,
     `accept/38-constant-eval-scope` e as formas novas da EDSL em `accept/37-edsl-literals`, com
     `test_convertedConstantAtRuntime` em `tests/semantica/test/Edsl.t.sol`.
   - **Script.** Um caso que não compila é uma divergência ("não compila"): sai do lote, e os
     demais rodam.

6. **Diferenças fora do modelo.** A especificação lista as diferenças deliberadas que o teste
   diferencial deve evitar. Três delas os geradores não evitam por construção, e
   `scripts/check-difftest.py` lista os casos que caem nelas como "fora do modelo", com o motivo,
   sem contá-los como divergências:
   - **pré-compilados** (`0x01` a `0x11`, contas sem código no MiniSol; um literal de endereço
     pequeno num programa gerado alcança um deles) e **gás**: o caso que falha é reexecutado com
     rastreamento, e o rastro mostra uma chamada a um pré-compilado (`PRECOMPILES::`) ou um
     `OutOfGas`. Na semente 0, o programa gerado 52 chama `address(13)` (o pré-compilado
     BLS12-381 G2Add do Prague), que no EVM falha e consome todo o gás repassado;
   - **dados de revert com várias falhas**: no gerador legado, o passo devia reverter e reverteu,
     com outros dados. Na semente 2, o programa gerado 776 calcula
     `(int8(28) ** type(uint8).max) ** (sU8 / sU8)` com `sU8 = 0`: os dois operandos falham, e a
     semântica (como o via-IR) relata o da esquerda, `Panic(0x11)`, mas o legado avalia antes o
     da direita e relata `Panic(0x12)`. O status e o estado são os mesmos.

7. **CI.** O job Haskell escreve 300 programas gerados e 10 sequências de cada exemplo, com a
   semente igual ao número da execução do CI, para que cada execução teste casos novos. O job
   `difftest` os roda com os dois geradores. Uma divergência aparece com o nome do caso e a
   semente, e `difftest-gen DIR 300 SEMENTE --examples examples 10` a reproduz.

## Verificação

- `cabal test solpbt-difftest`: 200 programas gerados se montam e se exportam.
- Controles negativos: num caso gerado, alterar um dado de retorno esperado, os dados de um log
  ou um saldo faz o teste falhar com `SolpbtStepDiffers`, `SolpbtLogDiffers` ou
  `SolpbtBalanceDiffers`, nos dois geradores.
- Rodadas locais, nos dois geradores:

  | Semente | Programas gerados | Sequências de exemplos | Passos | Divergências | Fora do modelo (casos) |
  |---|---|---|---|---|---|
  | 1 | 2 000 | 600 | 50 466 | 0 | 0 |
  | 2 | 5 000 | 1 500 | 126 554 | 0 | 13: 12 pré-compilados, 1 legado com outra falha |

  As duas rodadas são da versão final (com a correção do item 5). Antes dela, a semente 2 parou
  no programa 997, que não compilava, e uma rodada da semente 1 com 2 600 casos não tinha
  mostrado divergências: a forma que o solc rejeita é rara nos programas gerados.

## Consequências

- A base de confiança não muda. O teste diferencial confere juntos a semântica, a extração, o
  pretty-printer e a exportação: uma divergência pode estar em qualquer um deles.
- O que o teste não cobre: implantações dentro das sequências, funções `payable` e mais de um
  parâmetro nos programas gerados (vêm só dos exemplos), `string` e o que ainda não tem forma
  em `Surface.v`.

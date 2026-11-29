# ADR 0020 — F5: EDSL Haskell tipada

- **Status:** aceita (F5, 2026-11-27)
- **Refina:** D6 e D11 do plano, ADR 0010 (elaboração da forma concreta), ADR 0007 (API de execução)

## Contexto

A F5 entrega a EDSL tipada: GADTs e DataKinds, combinadores e a geração da forma concreta
(`coq/Surface.v`), que a elaboração e o type checker extraídos do Rocq conferem. O critério de
pronto é duplo: programas mal tipados não compilam em Haskell, e todo programa da EDSL passa no
type checker extraído. Até aqui os programas Haskell eram escritos com `SolPbt.Core.Build`, que
não confere nada: um erro só aparecia na elaboração.

## Decisão

1. **Pacote.** `hs/solpbt-edsl` produz a forma concreta e a entrega à elaboração extraída;
   contratos são executados só pela API `SolPbt.Core.World` (`newWorldFromSource`). O núcleo e
   o Rocq não mudam.

2. **Tipos.** Os tipos valor são tipos Haskell com valores (`UInt n`, `SInt n`, `BytesN n`,
   `Address`, `AddressPayable`, `Bool`, `EnumOf e`, `Contract d`), e a EDSL só aceita valores
   desses tipos (`ValueType`). Os tipos referência (`Mapping`, `Array`, `DArray`, `Struct`) não
   têm valores; `Mem` marca a memória. Uma struct é um tipo Haskell com a lista de campos no
   nível de tipos (`SolStruct`); um enum é um tipo Haskell enumerado (`SolEnum`); um contrato é
   um tipo marcador. O nome Solidity é o nome do tipo Haskell. As regras de boa formação
   (larguras, `bytes1..32`, chave de mapeamento, memória sem mapeamento, parâmetros e retornos,
   getters, conversões, operadores) são famílias de tipos com mensagens de erro.

3. **Expressões.** A AST é um GADT `Exp ctr e l t`: o contrato, o **efeito** (a permissão que a
   expressão exige, de expressão constante a `view`, e se ela usa `msg.value`), o **lugar** (um
   valor, uma local, um lugar em storage, em memória ou uma `immutable`, como em `lv_type`) e o
   tipo. O efeito é calculado pelos combinadores (`Join`) e conferido pelo comando que usa a
   expressão (`EffOk`). Assim os handles e as locais são valores monomórficos, que funcionam com
   `mdo`, e a mesma variável de estado serve em funções `view` e nas que alteram o estado.

4. **R-EFFECTS por construção.** Nenhuma expressão altera o estado: numa expressão, uma chamada
   interna só vai a funções `pure` ou `view` sem parâmetro em memória, e uma chamada externa só
   é estática. As demais chamadas são comandos (`call_`, `callAs`, `ext_`, `extAs`, `try_`). Com
   isso `eff` é falso em toda expressão, e `group_ok`, `effects_ok` e `indexed_ok` valem sempre.

5. **Comandos.** A mônada `Code s` é indexada pelo contexto: contrato, permissão, `msg.value`,
   retornos, laço, `unchecked` e construtor. Locais são ligadas por binders Haskell, com nomes
   novos na função e diferentes dos membros, tipos, modificadores, constantes, contratos e
   palavras reservadas do Solidity (R-SHADOW por construção); corpos de blocos devolvem `()`,
   então nenhuma local escapa do escopo. O compilador confere o tipo de `return`, `break` só em
   laço, `unchecked` não aninhado, `immutable` só no construtor e escritas só num contexto que
   altera o estado.

6. **Atribuições** seguem `assign_ok`: um lugar de storage de tipo referência recebe um objeto
   em memória (`Src`); `copy` marca a cópia de storage para memória, implícita na forma
   concreta, e é `view` porque ler um componente dela lê o storage; `push` e `pop` só em arrays
   dinâmicos em storage; `delete` segue `delete_ok`.

7. **Modificadores.** `around`, `before` e `after` geram exatamente um `_`, no nível de cima do
   corpo (R-PLACEHOLDER). Um modificador declara a permissão e o uso de `msg.value`, e a
   aplicação a uma função confere esses dois contra o contexto dela.

8. **Declarações.** O construtor de contratos (`ContractM`, preguiçoso, com `MonadFix`) devolve
   handles tipados para variáveis, funções, eventos, erros e modificadores, e o handle do getter
   das variáveis públicas. Interfaces declaram só funções `external`. Uma chamada externa é
   tipada pelo handle da função do contrato chamado, e uma chamada a outro contrato não passa
   structs nem enums (`ext_ok`).

9. **Literais.** A tradução escreve um literal com o tipo explícito, `T(z)`, exceto onde a
   elaboração dá a ele exatamente o tipo da EDSL (inicializadores, argumentos, `return`,
   atribuições, índices, o operando ao lado de um não literal, o expoente e o deslocamento).
   Assim um literal nunca é dobrado com outro nem recebe o tipo móvel; literais negativos são o
   menos unário, e `bytesN` tem todos os dígitos. Um operador nunca fica entre dois operandos
   avaliáveis na compilação (um literal sem tipo explícito e uma constante, ou duas constantes):
   a constante sai convertida para o próprio tipo (`126 * int8(CI)`, `uint16(B) / 20`), e a
   conta é feita na execução, como as demais. Assim a EDSL nunca produz um erro de avaliação de
   constantes. Até a F9, só o divisor de uma divisão entre avaliáveis era convertido; o teste
   diferencial mostrou que o solc ainda avalia as partes do dividendo (ADR 0024). Os fatos estão
   no corpus (`accept/37-edsl-literals.sol`) e no EVM (`test_typedLiteralsNotFolded`,
   `test_typedDivisorAtRuntime`, `test_convertedConstantAtRuntime`,
   `test_negativeAndBytesLiterals`, em `tests/semantica/test/Edsl.t.sol`). Pelo ADR 0021, um
   literal `bytes20` é `bytes20(uint160(z))` (40 dígitos seriam um literal de endereço), e
   um literal à esquerda de um `bytesM` sempre tem o tipo explícito.

10. **Erros residuais.** A montagem (`program`) confere o que o compilador Haskell não vê: nomes
    de membros repetidos ou inválidos (inclusive iguais a contratos e tipos), contratos com o
    mesmo nome, literais numéricos fora da faixa (`fromInteger`), índices literais fora de um
    array fixo ou de um `bytesN`, structs recursivas, enums inválidos, structs diferentes com o
    mesmo nome, tipos de contratos fora do programa, mais de um construtor, `receive` ou
    `fallback`, e cláusulas `catch` repetidas. Tudo o que a montagem aceita passa na elaboração
    e no type checker.

11. **API.** `SolPbt.EDSL` tem lista de exportação explícita: os construtores ficam escondidos,
    então handles, locais e comandos só são criados pelos combinadores; as classes internas não
    são feitas para instâncias do usuário. Os operadores têm os nomes do Prelude (`+`, `==`,
    `&&`, ...), que o módulo do usuário esconde.

## Consequências

- Os 14 exemplos estão reescritos na EDSL (`SolPbt.EDSL.Examples.*`). Cada um tem a mesma
  interface externa que a versão de `SolPbt.Core.Examples` e o mesmo comportamento em 150
  sequências aleatórias de transações, inclusive getters (resultados, dados de revert e
  eventos); os resultados daquelas versões são confirmados no EVM. Os dois bancos de `Bank` vêm
  da mesma função Haskell. (Desde a F8, esse teste fica em `hs/solpbt-pbt/test/EdslExamples.hs`,
  porque usa o gerador de chamadas do motor; ver ADR 0023.)
- A propriedade da F5 é testada com um gerador de contratos que usa só a API pública: tipos
  valor, structs, arrays e mapeamentos em storage, memória, constantes, eventos, erros,
  modificadores, chamadas internas e externas (por `this`), chamada de baixo nível, `try`,
  laços e `unchecked`. Os 400 contratos de cada execução se montam e passam na elaboração e no
  type checker.
- O corpus `hs/solpbt-edsl/ill-typed/` tem 33 programas mal tipados, cada um com a mensagem
  esperada, e um controle bem tipado; `scripts/check-edsl-ill-typed.py` os compila no CI.
  (`-fdefer-type-errors` não serve: uma restrição sem métodos nunca é usada, e o erro adiado
  nunca aparece.)
- A EDSL é mais restrita que o MiniSol em alguns pontos: sem conversões implícitas (use
  `conv`), o `_` só no nível de cima do modificador, `copy` sempre `view`, retornos sempre com
  nome e sem `for`. Nenhum desses limites afeta os exemplos.
- `SolPbt.Core.Build` continua para os testes do núcleo; programas novos são escritos na EDSL.
- Verificações: Haskell 223 testes no núcleo, 37 no motor PBT e 61 na EDSL; corpus 239 casos e
  16 exemplos; EVM 181 testes por gerador; os teoremas não mudam.

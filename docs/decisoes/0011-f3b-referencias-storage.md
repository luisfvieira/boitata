# ADR 0011 — F3b, incremento 3a: arrays, structs e enums em storage

- **Status:** aceita (F3b, incremento 3a, 2026-11-24)
- **Refina:** ADR 0006 (ordem da F3b), ADR 0010 (elaboração)

## Contexto

O próximo item da ordem do ADR 0006 é "arrays, structs e memória (heap)". As duas metades
custam coisas muito diferentes:
- **Referências em storage** cabem no estado atual. A árvore de storage ganha structs e
  arrays, os caminhos ganham seletores de campo e de índice, e um ponteiro de storage já é um
  valor (`VPtr`). Os juízos continuam com o mesmo estado.
- **Memória** muda a forma do estado de todos os juízos: `Σ = (h, σ)`, com um heap que
  sobrevive às chamadas internas e some na fronteira da transação. Toda regra, o
  interpretador e todas as provas passam a carregar o heap, e o invariante de T3 ganha a boa
  formação do heap (referências alocadas, com objetos do tipo certo).

Fazer as duas juntas misturaria a parte mais trabalhosa das provas (o heap) com a parte que só
estende as definições existentes.

## Decisão

1. **O incremento 3 é dividido em dois.** O 3a, este, traz arrays, structs e enums em
   storage. O 3b traz a memória: o heap, locais e parâmetros em `memory`, construtores de
   struct, `new T[](n)`, cópias entre storage e memória, e funções públicas com parâmetros e
   retornos de tipo referência.

2. **Tipos autodescritivos.** Na forma anotada, um tipo nomeado carrega a sua definição:
   - `TEnum E n`: o enum `E` com `n` membros;
   - `TStruct S [τ1; ...; τk]`: a struct `S` com os tipos dos campos (o grafo de structs é
     acíclico, R-RECURSIVE-STRUCT, então o tipo é finito);
   - `TArray τ n` e `TDArray τ`.

   Assim, `vtype_ok`, `zero_sv`, a validação da ABI e a tipagem não precisam de uma tabela de
   declarações: o tipo basta. A elaboração resolve os nomes (`sc_structs` e `sc_enums` na
   forma concreta) e expande as definições. Os nomes dos campos só existem na forma concreta;
   a anotada acessa campos pelo índice.

3. **No 3a, toda expressão de tipo referência denota storage**, como os mapeamentos no M1: o
   seu valor é um caminho (`VPtr`). Uma local de tipo referência é um ponteiro de storage, e
   precisa de inicializador (R-STORAGE-INIT). O marcador de localização entra no 3b, junto com
   a memória.

4. **Storage.**
   - `SStruct [sv1; ...; svk]`, `SFix τ n E` e `SDyn τ n E`, com `E` um mapa finito esparso de
     índices para valores (posições ausentes valem o padrão de `τ`). Um array fixo grande não
     ocupa nada até ser escrito. Com construtores distintos para os dois arrays, `limpa` e
     `atrib` são calculadas sobre a árvore, sem o tipo, como `carrega` (ADR 0006).
   - `Maps.v` ganhou `ZMap.mapi` (`Data.Map.mapMaybeWithKey`) e `ZMap.union`
     (`Data.Map.union`), com os lemas `get_mapi` e `get_union` e propriedades no teste
     Haskell; são as operações que `limpa` e `atrib` precisam sobre os elementos.
   - Seletores `SelField i` e `SelIdx n`, além de `SelKey k`.
   - `E` pode ter entradas em posições `>= n`, como na especificação: `pop` limpa o elemento
     removido, mas `push` não zera a posição nova (`test_danglingAfterPop`).
   - Operações: `lê`, `escreve` generalizada para gravar um valor de storage inteiro no fim
     do caminho, `len`, `limpa` (`delete`, `pop`), `atrib` (cópia de storage para storage,
     que encolhe e zera o excedente), `push` e `pop`.

5. **Sintaxe anotada nova.**
   - `EField e i`, `EArrIdx e1 e2` (indexação de array, separada de `EIndex`, que é a de
     mapeamentos e verifica limites) e `ELength e`.
   - `SDelete lv`, `SPush lv e?` e `SPop lv`.
   - A atribuição a um alvo de storage de tipo referência é uma cópia profunda (`atrib`); a
     atribuição a uma local ponteiro reaponta o ponteiro.
   - Funções `internal`/`private` podem ter parâmetros ponteiros de storage. Funções
     públicas continuam só com tipos valor, até o 3b.
   - Getters de variáveis públicas: um parâmetro `uint256` por nível de array, e uma struct
     devolve os seus campos que não são arrays nem mapeamentos (seção "Getters"). No 3a, o
     getter só pode devolver tipos valor (`getter_ok`): um campo struct precisa de memória.
   - Enums: valores são literais `ELit (TEnum E n) (VInt j)`; conversões entre inteiros sem
     sinal e enums (CE-Enum, CE-LitE), com `Panic(0x21)` fora da faixa; `type(E).min`/`max`;
     comparações; chaves de mapeamento.

6. **Teoremas.** Os cinco obrigatórios, a completude e os da elaboração são estendidos ao
   fragmento. O invariante de T3 passa a exigir storage bem tipado para os tipos novos, e
   caminhos bem tipados para todos os ponteiros (em locais, inclusive os parâmetros de
   funções internas). Um ponteiro pendente, depois de `pop`, continua bem tipado: os caminhos
   são verificados pelo tipo, e não pelo comprimento.

7. **Exemplo e EVM.** Um contrato com struct, array dinâmico de structs, array fixo, enum,
   `push`/`pop`/`delete`, ponteiros de storage e getters, com os resultados confirmados no
   EVM nos dois geradores.

8. **Fatos conferidos no caminho.**
   - O getter de um array público com índice fora do comprimento reverte **sem dados**, e não
     com `Panic(0x32)` como o acesso `a[i]` (`test_getterOutOfRange`, nos dois geradores).
   - `push` num array com `2^64` elementos ou mais: o gerador via-IR reverte com
     `Panic(0x41)` (conferido no código gerado por `solc --ir`); o legado não verifica e
     incrementa o comprimento. A divergência exige `2^64` chamadas. A formalização segue o
     via-IR, o que mantém os comprimentos em `[0, 2^64]` no invariante de T3.
   - Arrays fixos têm até `2^256 - 1` elementos (caso `type/array-length-too-large`).

9. **Elaboração.** A forma concreta ganhou tipos nomeados (`SyNamed`), declarações de structs
   e enums, `e.fl`, `E.V`, `e.length` de arrays, `delete`, `push` e `pop`. A elaboração
   resolve os nomes (uma struct recursiva esgota a profundidade e é rejeitada), confere as
   declarações de tipos (nomes distintos entre si e dos membros, campos e membros distintos,
   nenhuma local com o nome de um tipo) e rejeita índices literais fora de arrays fixos.
   `coerce` passou a aceitar uma expressão do próprio tipo de destino mesmo que ele seja
   referência (ponteiros de storage, cópias).

## Consequências

- O 3a não mudou a forma do estado nem a dos juízos. T1, a completude e T5 absorveram as
  regras novas com a automação existente. T3 mudou mais: o invariante das locais passou a
  ser `val_ok` (valor ou caminho bem tipado), e cada operação de storage (`limpa`, `atrib`,
  `push`, `pop`, getters) ganhou um lema de preservação. Todos os teoremas continuam sem
  axiomas.
- Exemplo `examples/Registry.sol`: os resultados esperados nos testes Haskell foram
  confirmados no EVM nos dois geradores (`ExamplesF3bRegistryTest`).
- `ty` passa a ser um tipo indutivo aninhado (listas de tipos em `TStruct`), com um princípio
  de indução próprio.
- O 3b fica com a memória inteira e com o marcador de localização dos tipos.

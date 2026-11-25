# ADR 0012 — F3b, incremento 3b: memória (heap)

- **Status:** aceita (F3b, incremento 3b, 2026-11-24)
- **Refina:** ADR 0011 (divisão do incremento 3), ADR 0010 (elaboração)

## Contexto

O ADR 0011 deixou para o 3b a memória inteira: o heap, locais e parâmetros em `memory`,
construtores de struct, `new T[](n)`, cópias entre storage e memória, e funções públicas com
parâmetros e retornos de tipo referência. Esse último item é de outra natureza. Ele não mexe
no heap de uma chamada interna, e sim na fronteira da ABI: as transações passariam a carregar
valores profundos (structs e arrays) em vez de valores escalares, e isso muda a API Haskell
(`SolPbt.Core.World`), os geradores do motor PBT e a validação dos argumentos.

## Decisão

1. **O 3b cobre o heap dentro de uma transação; a fronteira da ABI fica para o 3c.** O 3c
   traz os valores profundos nas transações: parâmetros e retornos de tipo referência em
   funções públicas e no construtor, e getters que devolvem campos struct. No 3b, funções
   públicas continuam com parâmetros e retornos de tipo valor; funções `internal`/`private`
   podem receber e devolver referências em memória.

2. **Localização nos tipos.** A forma anotada ganha `TMem τ`, que é o $\tau@\lmem$ da
   especificação: uma referência para um objeto em memória de tipo `τ` (struct ou array, sem
   mapeamentos). Um tipo referência sem marcador continua denotando storage, como no 3a.
   `TMem` só aparece no topo de um tipo: os componentes de um objeto em memória têm o tipo
   `mem(τ_i)`, que é `τ_i` para tipos valor e `TMem τ_i` para referências. Na forma concreta,
   `SyMem t` marca uma local, um parâmetro ou um retorno em `memory`.

3. **Heap.** `Σ = (h, σ)`: os juízos passam a carregar um `mstate` com o heap e o estado
   global. O heap é um mapa finito de referências para objetos `HObj τ [v1; ...; vn]`, com o
   tipo do objeto, como os valores de storage (ADR 0011). Os componentes de tipo referência
   guardam referências, por isso objetos podem ser compartilhados (`test_aliasing`). A
   alocação é determinística: um contador dá a próxima referência livre. Cada transação
   começa com um heap vazio, e o heap some no fim dela.

4. **Cópias explícitas.** A cópia de storage para memória ($\mathsf{passa}$ de $\lstor$
   para $\lmem$) vira um nó explícito, `EToMem τ e`, que a elaboração insere onde a
   especificação aplica $\mathsf{passa}$: inicializadores, atribuições a locais e lugares em
   memória, argumentos de chamadas internas e de construtores de struct, e `return`. Assim,
   como as conversões (ADR 0010), as regras da forma anotada exigem tipos idênticos, e ligar
   um valor a uma local ou a um lugar em memória só compartilha. A cópia de memória para
   storage continua implícita na gravação (`atrib`), como a de storage para storage.

5. **Sintaxe anotada nova.** `EToMem τ e`, `EStruct τ [e1; ...; en]` (construtor de struct,
   argumentos da esquerda para a direita) e `ENew τ e` (`new τ[](e)`, `Panic(0x41)` a partir
   de $2^{64}$ elementos). `EField`, `EArrIdx` e `ELength` passam a aceitar referências em
   memória, e o lugar novo `PMem r i` é o componente `i` do objeto `r`. `delete` de uma local
   ou de um lugar em memória de tipo referência grava um objeto novo zerado
   (`test_deleteMemory`).

6. **Tipagem.**
   - Ler e escrever em memória não exige `view`; um acesso a um membro através de um
     ponteiro de storage exige. Como no solc, reapontar um ponteiro de storage, passá-lo a
     uma função interna e copiá-lo para a memória não exigem `view`: a cópia `EToMem` não
     muda a mutabilidade (`accept/29-memory`). A regra T-Local da especificação dizia o
     contrário para os ponteiros de storage e foi corrigida.
   - R-EFFECTS: uma chamada a uma função com parâmetro em memória tem efeito, mesmo `pure`
     (`restrict/effects-memory-alias`).
   - A cópia de memória para storage de um tipo com array de structs é rejeitada
     (R-STRUCT-ARRAY-COPY).
   - Uma declaração sem inicializador de tipo em memória aloca um objeto zerado
     (`test_defaults`), e os retornos em memória de uma função interna começam como objetos
     novos a cada chamada (`test_memoryReturns`).
   - Na forma concreta, o construtor de struct é uma chamada com o nome da struct; como os
     nomes de tipos e de funções são distintos (`tdecls_ok`), a elaboração os distingue.

7. **Fuel.** O interpretador cobra, antes de alocar ou de copiar para memória, um custo
   proporcional ao tamanho do objeto, e devolve `OutOfFuel` quando o fuel não basta
   (seção "Fidelidade", item "Alocação de memória"). Para copiar do storage, o custo é
   calculado sobre a árvore esparsa, sem percorrer as posições ausentes; para isso `Maps.v`
   ganha `ZMap.sum` (`Data.Map.foldrWithKey` com `+`, que não depende da ordem). A extração
   ganha realizadores para `Z.of_nat` (a identidade) e `Z.to_nat`, que sem eles percorrem o
   número em unário: o fuel passa por `Z.of_nat` em cada alocação, e sem o realizador os
   testes Haskell levavam minutos.

8. **Teoremas.** O invariante de T3 ganha a boa formação do heap: cada objeto tem
   componentes do tipo certo, e toda referência em locais ou no heap aponta para um objeto
   do tipo esperado. Os tipos dos objetos nunca mudam e o heap só cresce, então uma
   avaliação preserva a boa tipagem das referências do chamador. T5 não muda: o heap não
   sobrevive à transação.

9. **Fatos conferidos no EVM, nos dois geradores** (`Memory.t.sol`):
   - cada elemento de tipo referência de `new T[](n)` e de um array fixo zerado é um objeto
     próprio (`test_distinctElements`);
   - o construtor de struct copia um argumento em storage e compartilha um em memória, e
     avalia os argumentos da esquerda para a direita (`test_constructorArguments`);
   - um retorno em memória começa como um objeto novo a cada chamada, e devolver um
     parâmetro devolve a mesma referência (`test_memoryReturns`);
   - gravar num campo ou elemento em memória compartilha uma origem em memória e copia uma em
     storage; um argumento em storage para um parâmetro em memória é copiado
     (`test_fieldWrites`);
   - a cópia de memória para storage encolhe o array dinâmico do destino
     (`test_copyShrinks`).

## Consequências

- A forma do estado de todos os juízos muda para `mstate`. O interpretador e as provas
  passam a carregar o heap; a API Haskell não muda, porque o heap nasce e morre dentro de uma
  transação.
- T1, a completude e T5 absorveram as regras novas com a automação existente; a completude
  escolhe o fuel somando o custo das alocações. T3 ganhou `heap_ok`, `hext` e os lemas de
  alocação, de cópia e de escrita no heap. Os teoremas continuam sem axiomas.
- Exemplo `examples/Ledger.sol`: os resultados esperados nos testes Haskell foram
  confirmados no EVM nos dois geradores (`ExamplesF3bLedgerTest`). O benchmark continua
  perto de 180 mil tx/s.
- O 3c fica com os valores profundos na fronteira da ABI.

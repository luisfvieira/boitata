# ADR 0033 — F13c: declarações de nível de arquivo e nomes qualificados

- **Status:** aceita (F13c, 2026-12-01)
- **Refina:** ADR 0004 (escopo do MiniSol), ADR 0006 (formalização em incrementos),
  ADR 0010 (elaboração), ADR 0014 (eventos e erros), ADR 0018 (chamadas externas),
  ADR 0020 (EDSL), ADR 0022 (parser), ADR 0032 (F13b)

## Contexto

A especificação já incluía as declarações de nível de arquivo de `struct`, `enum`, `event` e
`error` e os nomes qualificados `D.T` (tipos, `D.E.V`, `emit I.E(...)`). O núcleo não os tinha:
o programa concreto era só uma lista de contratos, interfaces só declaravam funções, e uma
assinatura de outro contrato não podia ter structs nem enums (`unnamed` em `ext_ok`), porque o
contrato chamador não tinha como nomeá-los. Os casos `accept/13-errors` e `accept/15-events`
ficavam em `pendingCases`. Este é o terceiro incremento da F13.

No solc 0.8.39 foram conferidos (corpus):

- declarações de nível de arquivo, interfaces com structs, enums, eventos e erros, e os nomes
  qualificados em tipos, `D.E.V`, construtores `D.S(...)` (posicionais e nomeados),
  `emit D.E(...)`, `revert D.E(...)`, `require(c, D.E(...))` e `type(D.E).max`, inclusive o nome
  qualificado de uma declaração do próprio contrato (`accept/43-file-level-qualified`);
- structs de mesmo nome em contratos diferentes são tipos diferentes
  (`type/same-name-structs-distinct`);
- um nome sem qualificação não alcança outro contrato (`type/unqualified-foreign-struct`,
  `type/unqualified-interface-event`, já no corpus), um nome qualificado que o contrato não
  declara é erro (`type/qualified-unknown-member`, `type/qualified-event-unknown`), e só tipos,
  eventos e erros são membros visíveis pelo nome qualificado: `D.K` com `K` constante é erro
  (`type/qualified-constant`);
- nomes de nível de arquivo repetidos, ou iguais ao nome de um contrato, são erro
  (`type/file-level-duplicate`, `type/file-level-contract-name`);
- um membro ou uma local com o nome de uma declaração de nível de arquivo só gera aviso
  (`restrict/shadow-file-level-member`, `restrict/shadow-file-level-local`): R-SHADOW.

No EVM, nos dois geradores (`tests/semantica/test/FileLevel.t.sol`):

- a assinatura de um erro qualificado ou de nível de arquivo usa o nome simples: `IFacts.Missing`
  reverte com o seletor de `Missing(uint256)`, diferente do `Missing(address)` do contrato
  (`test_qualifiedErrorSelector`); o mesmo vale para o primeiro tópico de um evento
  (`test_qualifiedEventTopic`);
- um retorno de enum de outro contrato que não representa um membro reverte sem dados no chamador
  (`test_enumReturnDecoding`).

## Decisão

1. **Forma concreta.** `sprogram` passa a ser um registro com as structs, os enums, os eventos e
   os erros de nível de arquivo e os contratos. Um nome qualificado é um identificador com ponto
   nos construtores que já existiam: `SyNamed "D.S"`, `SxEnumVal "D.E" v`, o construtor
   `SxCall "D.S" args`, `SsEmit "D.Ev" args` e os erros de `revert` e `require`. Identificadores
   do Solidity não têm ponto, então não há ambiguidade, e `Surface.v` não ganha construtores.

2. **Nomes canônicos (`scope_c`).** Antes de elaborar um contrato `C`, a elaboração lhe dá as
   declarações que ele vê:
   - as structs e os enums de `C` passam a se chamar `C.S`, e os usos sem qualificação em `C`
     também;
   - as structs, os enums, os eventos e os erros de nível de arquivo entram com o nome simples;
   - os de cada outro contrato ou interface `D` entram com o nome qualificado `D.N`;
   - os eventos e os erros de `C` ficam com o nome simples, e um uso qualificado `C.E` passa ao
     nome simples.

   Assim um tipo tem o mesmo nome anotado em todo o programa: `D.S` em `C` é o mesmo
   `TStruct "D.S" τs` que `S` em `D`, e as structs `S` de dois contratos são tipos diferentes.
   Com isso `ext_ok` deixa de exigir `unnamed`: structs e enums passam de um contrato a outro.
   Um nome qualificado que não denota uma declaração não é visível no contrato, e a elaboração o
   rejeita. O restante da elaboração não muda: ela recebe o contrato já autocontido.

3. **Núcleo.** A semântica e a tipagem não mudam. A assinatura de um erro (`err_sig`) usa o nome
   simples (`base_name`), e o exportador de testes Foundry faz o mesmo com os eventos. A
   formalização é a mesma de antes sobre o contrato autocontido: T1 a T6 e os teoremas da
   elaboração continuam sem `Admitted`.

4. **F-Programa e F-Interface (`prog_ok`, `iface_ok`).** Os nomes de nível de arquivo (contratos,
   interfaces, structs, enums, eventos e erros) são distintos. Nenhum membro tem o nome de uma
   declaração de nível de arquivo (R-SHADOW). As declarações de tipos de cada contrato são
   conferidas também antes da qualificação (`tdecls_ok`), para que uma local com o nome de uma
   struct do contrato continue rejeitada. Uma interface pode declarar structs, enums, eventos e
   erros, com nomes distintos.

5. **Haskell.**
   - **Parser.** Lê as declarações de nível de arquivo e os nomes qualificados `D.T`, com `D` um
     contrato ou uma interface; os argumentos nomeados de `D.S({...})` seguem os campos de `S` em
     `D`. `D.m` fora de uma chamada vira o nome `"D.m"`, que a elaboração rejeita.
   - **Pretty-printer.** Imprime as declarações de nível de arquivo antes dos contratos.
   - **EDSL.** Uma struct ou um enum declara onde fica: `type StructScope S = 'FileScope` e
     `type EnumScope E = 'FileScope` (o padrão é `'ContractScope`, uma cópia em cada contrato
     que o usa, como antes). `fileEvent` e `fileError` criam eventos e erros de nível de arquivo,
     que qualquer contrato usa; a declaração entra no programa quando um contrato a usa. Só
     structs e enums de nível de arquivo passam a outro contrato numa chamada externa e aparecem
     em interfaces e nos parâmetros de declarações de nível de arquivo (restrições de tipo
     `Shared`, casos `ill-typed/32`, `43` e `44`, e o controle `45`). A EDSL não escreve nomes
     qualificados: o que é compartilhado é de nível de arquivo. Erros residuais novos da montagem:
     declarações de nível de arquivo diferentes com o mesmo nome, nomes de nível de arquivo
     repetidos ou iguais a nomes de contratos ou membros, e uma struct de nível de arquivo cujo
     campo é uma struct ou um enum de contrato.
   - **Gerador aleatório.** O enum e o erro dos programas gerados são de nível de arquivo.
   - **Nomes canônicos visíveis.** Os tipos anotados mostram os nomes canônicos (`Pool.Position`),
     por exemplo nos comentários dos testes exportados.

6. **Exemplo.** `examples/Market.sol` é um livro de ofertas: a struct, o enum, o evento e o erro
   são de nível de arquivo, e o operador chama o livro por uma interface cujas assinaturas usam a
   struct. Tem `BookTest` (invariante de conservação das quantidades) e uma versão na EDSL. Os
   resultados esperados estão em `hs/solpbt-core/test` e foram confirmados no EVM em
   `tests/semantica/test/ExamplesF13.t.sol`.

## Consequências

- **`pendingCases`.** Saem `accept/13-errors` e `accept/15-events`. Ficam `accept/04-fixed-bytes`
  (`b.length` de `bytesM`) e `type/array-length-too-large` (tamanho de array por constante), da
  F13d.
- **Tamanho dos contratos anotados.** Cada contrato anotado leva as structs, os enums, os eventos
  e os erros de todo o programa que ele vê. Isso não muda a execução: as buscas são por nome.
- **Fora:** constantes e funções de nível de arquivo (OUT-FREE-FUNCTION) e o acesso qualificado a
  membros que não são tipos, eventos ou erros, como no solc.

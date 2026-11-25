# ADR 0013 — F3b, incremento 3c: valores profundos na fronteira da ABI

- **Status:** aceita (F3b, incremento 3c, 2026-11-25)
- **Refina:** ADR 0012 (memória), ADR 0011 (getters), ADR 0007 (API de execução)

## Contexto

O ADR 0012 deixou para o 3c a fronteira da ABI: funções públicas e o construtor com parâmetros
e retornos de tipo referência, e getters que devolvem um campo struct. Até o 3b, uma transação
carregava uma lista de valores escalares (`value`) e devolvia outra. A especificação já define
os *valores profundos* (`d ::= v | [d1, ..., dn] | <d1, ..., dn>`, seção "Valores") e as
funções `aloca` e `prof`, que levam um valor profundo para o heap e de volta.

## Decisão

1. **Valores profundos nas transações.** `State.v` ganha `dval` (`DVal v`, `DArr ds`,
   `DTup ds`, este para structs). `TxCall` e `TxDeploy` carregam `list dval`, e
   `TxSuccess` devolve `list dval`. O heap continua nascendo e morrendo dentro da
   transação: os argumentos são alocados num heap vazio (`alloc_args`, o `aloca` da
   especificação), e os retornos são lidos de volta (`prof_rets`, o `prof`). Um objeto
   compartilhado aparece por inteiro em cada posição do retorno (`test_deepReturns`).

2. **Validação (`trad`).** `dval_ok t d` exige a forma do tipo (array fixo com exatamente `n`
   elementos, struct com um valor por campo, escalar onde se espera tipo valor) e valida cada
   componente de tipo valor, mesmo os que a função não lê: no EVM, o decodificador copia o
   argumento inteiro para a memória (`test_deepArgumentDecoding`). Um argumento inválido
   reverte sem dados, como no 3b. Um array dinâmico tem no máximo `2^64` elementos, o mesmo
   limite dos objetos em memória; um argumento maior não cabe nos dados de uma transação.

3. **Assinaturas.** Parâmetros e retornos de funções `public`/`external` e parâmetros do
   construtor são tipos valor ou referências em memória (`decl0_ok`); ponteiros de storage
   continuam só em funções `internal`/`private` (`type/storage-param-public`).

4. **Getters.** O getter de uma struct omite os arrays e mapeamentos do primeiro nível, mas
   devolve um campo struct por inteiro, inclusive os arrays dele (`test_structGetter`); o
   resultado é `prof_S` do valor de storage (`sv_prof`). Como no solc, uma variável pública é
   rejeitada se o getter devolveria um mapeamento aninhado (`type/getter-nested-mapping`) ou
   nada (`type/getter-all-members-omitted`). Esta segunda regra faltava no 3a: o type checker
   aceitava o getter vazio.

5. **Construtor.** Os argumentos do construtor são validados antes dos inicializadores (um
   argumento inválido reverte sem rodar código) e alocados depois deles. A ordem da alocação
   não é observável, porque endereços de memória não são, e assim a prova de T3 não precisa
   acompanhar o heap através dos inicializadores (`test_ctorDeepArgs`).

6. **Fuel.** Alocar os argumentos custa o tamanho deles (`dsizes`). Devolver um retorno custa o
   tamanho do valor profundo, que pode ser exponencialmente maior que o heap quando há
   compartilhamento (um array com `n` referências ao mesmo array de `n` elementos tem `n²`
   nós). A checagem `dfits` percorre o valor com um orçamento e para quando ele acaba. Como o
   código extraído é preguiçoso, `prof` só constrói a parte percorrida, e um retorno grande
   demais termina rápido em `OutOfFuel`. A completude só precisa de que `dfits` passe com fuel
   a partir do tamanho (`dfits_ge`).

7. **API Haskell.** `SolPbt.Core.World` passa a receber e devolver `Dval`: `uint`, `int`,
   `bytes`, `address` e `bool` constroem escalares, `arrayV` e `structV` constroem arrays e
   structs, e `readVar`, `readPath`, `getter` e `mappingEntries` devolvem `Dval`. O motor PBT
   gera structs campo a campo, arrays fixos com o comprimento do tipo e arrays dinâmicos curtos.
   No shrinking, um array dinâmico perde elementos e cada componente é reduzido, e o
   contraexemplo mostra structs como construtores (`Payment(alice, 0)`).

8. **Teoremas.** T1, T2, T4, T5 e a completude absorveram as regras novas. T3 ganhou
   `alloc_d_ok` e `alloc_args_ok`: os argumentos alocados são valores dos tipos dos parâmetros
   num heap bem formado. `prof` e `sv_prof` são totais: o resultado de uma transação nunca é
   `Stuck` por causa deles.

## Consequências

- Exemplo `examples/Payroll.sol`: os resultados dos testes Haskell foram confirmados no EVM nos
  dois geradores (`ExamplesF3bPayrollTest`). Os fatos novos estão em `Abi.t.sol`. O benchmark
  continua perto de 190 mil tx/s.
- Chamadas externas entre contratos (`E-Ext`) vão reutilizar `prof`, `dval_ok` e
  `alloc_args` quando entrarem.
- Funções com mais de um retorno continuam fora até as tuplas.
- Próximo incremento, na ordem do ADR 0006: eventos e erros customizados.

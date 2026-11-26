# ADR 0018 — F3b, incremento 8a: chamadas externas de alto nível

- **Status:** aceita (F3b, incremento 8a, 2026-11-26)
- **Refina:** ADR 0006 (ordem dos incrementos), ADR 0010 (elaboração em Rocq), ADR 0013
  (fronteira da ABI), ADR 0017 (ether)

## Contexto

O último item da ordem do ADR 0006 são as chamadas externas, `try`/`catch` e as chamadas de
baixo nível. A Parte II da especificação já define o juízo da chamada de mensagem
(⊢_msg, regras M1–M5), E-Ext, o modo estático, S-Try e S-Low, e `tests/semantica/Calls.t.sol`
confirma no EVM a maior parte dos fatos. O incremento é o maior até aqui: o chamado executa
noutro quadro e noutro contrato, então o quadro deixa de ser fixo nos juízos, e uma chamada
pode reentrar no chamador.

Antes de formalizar, os fatos que faltavam foram conferidos, nos dois geradores
(`tests/semantica/test/ExternalCalls.t.sol`): o retorno é a palavra do chamado decodificada com
o tipo do chamador (`int8` −1 vale 2^256 − 1 como `uint256`; `bool` vale 0/1; `bytes1` fica
alinhado à esquerda; `2` como `bool` falha); em modo estático, `push`, `pop` e `delete`
revertem sem dados, mas o `pop` de um array vazio dá `Panic(0x31)` antes; o modo estático é
herdado pelas chamadas do chamado; o chamado vê as escritas do chamador e escreve nele por
outra chamada; argumentos em memória são copiados; e o despacho compara assinaturas canônicas.
No solc 0.8.39: tipos de contrato admitem comparações (entre o mesmo tipo), não convertem
implicitamente para `address`, só convertem explicitamente de e para endereços, e uma função
`pure` pode chamar uma função externa `pure`, mas não `view`.

## Decisão

1. **Divisão.** O incremento é dividido, como o 3 foi (3a, 3b, 3c). O **8a** traz tipos de
   contrato, interfaces com assinaturas de funções, `this`, a chamada externa como expressão
   (um retorno) e como comando, com valor, a chamada de mensagem com as regras M1–M4 (M5 sem
   `fallback`: falha), getters como funções externas, o modo estático e a reentrância. O
   **8b** traz `receive`, `fallback`, `try`/`catch` e a chamada de baixo nível, que só
   acrescentam regras ao juízo da chamada de mensagem.

2. **Juízos.** O quadro Φ ganha `fr_static` e passa a ser índice de todos os juízos; o
   programa é parâmetro (uma `Section` em `Semantics.v` e em `Interp.v`). Dois juízos novos
   entram no bloco mútuo: `ext_call` (E-Ext: alvo, valor e argumentos avaliados como uma
   lista, valor em modo estático e destino sem código revertem no chamador, a chamada de
   mensagem, a tradução dos retornos e a alocação no heap do chamador) e `msg_call`
   (M1–M5: transferência, despacho por assinatura canônica, tradução dos argumentos, execução
   do chamado num quadro novo com heap vazio; numa falha, estado e log voltam aos anteriores).
   As transações mantêm as regras próprias. Cada comando que escreve em storage ou emite um
   evento ganha uma regra que reverte em modo estático, no ponto da escrita.

3. **Forma anotada.** `TContract D` é um tipo valor (um endereço). A chamada anotada
   `EExt e0 f ps rs m ev args` (e o comando `SExt`) traz a assinatura de `f` segundo o tipo do
   alvo: tipos dos parâmetros e dos retornos e a mutabilidade. A forma anotada não tem
   interfaces, e T-Ext só exige que os argumentos tenham os tipos anotados: a segurança de
   tipos não depende de a anotação coincidir com o chamado, porque o despacho e a tradução da
   ABI são dinâmicos. `this` elabora para `conv(address, contract C, this)`.

4. **ABI entre contratos.** `enc` e `dec` dão a palavra de 256 bits de um tipo valor; `dec`
   valida pela ida e volta. `trad` traduz valores profundos componente a componente (mesma
   forma, arrays fixos do mesmo comprimento); faltar um valor é falha, e sobras são
   ignoradas. `can` dá o tipo canônico (contratos e `address payable` são `address`, enums
   são `uint8`, structs são tuplas), e o despacho compara o nome e os tipos canônicos.

5. **Saldos.** Numa chamada de mensagem, o saldo do destino que deixaria de caber em
   `uint256` é tratado como o saldo insuficiente de M1 (falha sem dados): o mesmo critério de
   modelagem da validade das transações (ADR 0017), que numa rede real nunca se aplica.

6. **Provas.** T1, T2 e T5 seguem a estrutura anterior, com os juízos novos no bloco mútuo; T5
   ganha `msg_revert_atomic`. Em T3, `safe_x` e `safe_m` entram na indução sobre o fuel; o
   chamado é bem tipado porque o programa é (`HP : wt_program P`), e o seu quadro é válido
   porque o destino tem código. O ponto novo é o quadro do chamador depois da chamada: o
   lema `locality` (`Locality.v`, sobre o interpretador e sem tipagem) prova que uma execução
   só escreve no storage da própria conta e nunca muda código; como o chamado executa numa
   conta com código, o storage de uma conta sem código (um contrato em construção que chama
   outro no construtor) não muda. Os dez teoremas continuam fechados no contexto global.

7. **Elaboração.** A elaboração recebe a interface externa de cada contrato e interface do
   programa (`xtable_of`: funções `public`/`external` do cabeçalho depois de `prep`, inclusive
   os getters de constantes, e getters `view` das variáveis públicas). `SyNamed D` resolve
   para `TContract D` quando `D` é um contrato ou interface. `elaborate` confere as interfaces
   (`prog_ok`: só funções `external` sem corpo, parâmetros admissíveis em memória, nomes de
   contratos e interfaces distintos e diferentes dos membros) e as deixa fora do programa
   anotado. Uma assinatura de outro contrato com structs ou enums dele não se elabora: o
   chamador precisaria de nomes qualificados, que ainda não estão no fragmento.

8. **API Haskell.** `SolPbt.Core.Build` ganha `interface`, `extFun`, `thisE`, `extCall`,
   `extCallV`, `extS` e `extSV`; `newWorldFromSource` confere as interfaces (erro
   `InvalidInterfaces`). O motor PBT trata parâmetros de tipo contrato como endereços.

## Consequências

- Exemplo `examples/Vault.sol`: um cofre que paga pelo gancho de uma interface, um cliente
  (`Saver`) e um atacante que reentra no pagamento. Os resultados dos testes Haskell, inclusive
  a reentrância que reverte com o erro customizado do cofre, foram confirmados no EVM
  (`ExamplesF3bVaultTest`). Na variante que paga antes de debitar, o motor PBT quebra
  "soma dos saldos = totalDeposits" e reduz o contraexemplo a um depósito de 1 wei e um
  `attack{value: 1}`, também confirmado no EVM.
- Os fatos de `ExternalCalls.t.sol` também rodam no interpretador extraído
  (`hs/solpbt-core/test`), com os mesmos resultados.
- O gerador do QuickChick ganha uma função `external` `h` chamada por `this.h(...)`: chamadas
  estáticas dentro de expressões (as escritas de `h` revertem) e, como comandos, chamadas
  `view`, `nonpayable` e `payable` com valor; `h` pode reentrar em si mesma.
- Ficam para o 8b: `receive`, `fallback`, `try`/`catch`, a chamada de baixo nível e
  `payable(c)` para contratos com `receive`. Tipos, eventos e erros declarados em interfaces
  e nomes qualificados esperam as declarações de nível de arquivo.
- Verificações: Haskell 211 testes no núcleo e 35 no motor PBT; EVM 177 testes por gerador;
  corpus 224 casos e 16 exemplos; QuickChick 3 × 10 mil; benchmark ~150 mil tx/s; os dez
  teoremas, `msg_revert_atomic` e `locality` fechados no contexto global; PDF da
  especificação com 48 páginas.

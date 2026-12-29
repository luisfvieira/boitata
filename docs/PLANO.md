# Plano de implementação — Testes baseados em propriedades para contratos Solidity

Base: monografia "Uso de testes baseados em propriedades para verificação de contratos
inteligentes da plataforma Ethereum" (L. F. L. A. Vieira, orient. R. G. Ribeiro, UFOP, fev/2018).
O documento é a **Monografia I** (proposta); não existe versão final. Decisões que o texto
não tomou estão registradas aqui. A ferramenta se chama Boitatá (comando `boitata`) desde a versão
0.3.0; antes, `solpbt`, nome que ficou nos pacotes e módulos internos
([ADR 0042](decisoes/0042-nome-boitata.md)).

**Motivação do trabalho original:** contratos inteligentes movimentam valores altos e são
imutáveis depois de publicados, então erros precisam ser encontrados antes. Verificação formal
e análise estática exigem especialistas que a maioria das equipes não tem. **Objetivo:** avaliar
a eficácia de testes baseados em propriedades (QuickCheck) para encontrar falhas em contratos
Solidity, por meio de uma EDSL Haskell tipada, uma semântica operacional formal com
interpretador, um gerador de código Solidity e a integração com o QuickCheck.

## 1. Decisões

| # | Tema | Decisão |
|---|------|---------|
| D1 | Objetivo | Ferramenta útil no dia a dia para desenvolvedores Solidity |
| D2 | Versão alvo | Solidity 0.8.x mais recente (aritmética checked por padrão; `unchecked` modelado). Acompanhar a 0.9 |
| D3 | Escopo de execução | **Apenas o MiniSol** (interpretador formal). Backend EVM é trabalho futuro |
| D4 | Chamadas entre contratos | Incluídas no MiniSol (reentrância, contratos atacantes) |
| D5 | Herança | Fora do MiniSol inicial; trabalho futuro |
| D6 | Entrada | **Ambas**: EDSL Haskell tipada e parser de `.sol` (subconjunto MiniSol) |
| D7 | Propriedades | Interface principal em Solidity: funções `invariant_*` / `property_*` no contrato de teste, lidas pelo parser. API Haskell para casos avançados |
| D8 | Estudo de caso | BlackJack escrito do zero (versão correta + variantes vulneráveis) |
| D9 | Arquitetura formal | **Coq/Rocq é a fonte da verdade**: sintaxe, tipos, semântica e interpretador em Coq, extraídos para Haskell. O código que roda é o código provado |
| D10 | Semântica | Regras em papel (LaTeX) = semântica **relacional** em Coq + semântica **funcional** (interpretador com fuel) + prova de que concordam |
| D11 | Tipos | AST extrinsecamente tipada em Coq + relação de tipagem + type checker provado correto. GADTs só na EDSL Haskell |
| D12 | Teoremas | Ver seção 3 |
| D13 | Fidelidade ao Solidity real | Teste diferencial no CI contra `solc` + EVM (infraestrutura de teste, não recurso da ferramenta) |
| D14 | Repositório e ambiente | GitHub; desenvolvimento no Claude Code local; toolchain default GHCup + cabal, opam para Coq/Rocq |

## 2. Arquitetura

```
 .sol (MiniSol + invariant_*) ──parser──► AST não tipada ─┐
                                                          ▼
 EDSL Haskell tipada (GADTs) ──elaboração (Rocq)───► Core AST ──► type checker (Coq → Haskell)
                                                          │
                              ┌───────────────────────────┴──────────────┐
                              ▼                                          ▼
                Interpretador (Coq → Haskell)              Pretty-printer → .sol
                              │
                              ▼
                      Motor PBT: geradores · sequências de transações · atores e
                      contratos atacantes · ambiente (timestamp, value) · shrinking
                              │
                 relatório + contraexemplo exportado como teste Foundry

 Só no CI (teste diferencial): programas e sequências aleatórios → resultado esperado pelo
 interpretador → teste Foundry gerado → `solc` + `forge test` → divergência = bug na semântica,
 na extração ou no pretty-printer.
```

### Estrutura do repositório

```
boitata/
  CLAUDE.md
  docs/            PLANO.md · RELATORIO.md (resultados) · tutorial/ (exemplo testado no CI)
                   semantica/ (LaTeX: minisol.tex) · decisoes/ (ADRs)
  coq/             Maps.v · Syntax.v · Values.v · Keccak.v · State.v · Semantics.v (relacional)
                   Interp.v (funcional, fuel) · Typing.v · Typecheck.v · Soundness.v
                   Completeness.v · TypeSafety.v · Properties.v · ExtrSolPbt.v · Extract.v
                   qc/ (QuickChick)
  cabal.project    pacotes em hs/*
  hs/
    solpbt-core/   código extraído (extracted/, gerado) + wrappers: Interp (extraído), World (API de
                   execução), Build, Examples; bench/ (checkpoint do M1)
    solpbt-edsl/   AST tipada com GADTs/DataKinds + elaboração para Core
    solpbt-syntax/ AST não tipada, parser (megaparsec), pretty-printer (prettyprinter)
    solpbt-pbt/    geradores, runner stateful, shrinking, propriedades, relatórios, export Foundry
                   (versão mínima do M1: ADR 0008)
    solpbt-cli/    executável `boitata`: linha de comando, boitata.toml e NatSpec (ADR 0025)
    solpbt-difftest/ teste diferencial (só CI): casos aleatórios → testes Foundry estritos
                   (ADR 0024)
    solpbt-experiments/ mutador e harness das outras ferramentas, executável `solpbt-exp` (ADR 0029)
    solpbt-tutorial/ código Haskell do tutorial e testes que conferem o tutorial (ADR 0030)
  examples/        Adoption · MyToken (+ MyTokenM1 e variantes com bugs) · Bank (reentrância) · CoinFlip (commit-reveal) · demais exemplos dos incrementos, com contratos de teste
  case-studies/    BlackJack · ERC20 · Bank, cada um com a versão correta, variantes com defeitos e contrato de teste (F11b)
  experiments/     run.py (mutantes e comparação com Echidna/Medusa/Foundry), results/*.csv,
                   RESULTADOS.md (F11c)
  tests/minisol/   corpus do MiniSol: casos aceitos e rejeitados, conferidos contra o solc
  tests/semantica/ fatos de execução da semântica (Foundry, legado e via-IR)
  tests/pbt/       contratos com propriedades em Solidity e contraexemplos exportados (F8)
  tests/cli/       golden da CLI e projeto Foundry dos contraexemplos que ela exporta (F10)
  CHANGELOG.md     o que mudou em cada versão; a seção da versão vira as notas da release
  action.yml       GitHub Action (binário da release; .github/workflows/release.yml)
  ci/smoke/        projeto Foundry de fumaça da toolchain Solidity
  ci/release/      contêiner Ubuntu 22.04 que compila o binário da release (ADR 0041)
  scripts/         setup-toolchain.sh (inclui as ferramentas da F11c) · check-corpus.py
                   check-pretty.py · check-pbt-export.py · check-difftest.py
```

## 3. Formalização em Coq

- **Semântica relacional** big-step: transcrição das regras do documento LaTeX.
- **Semântica funcional**: interpretador com *fuel*; esgotamento gera `OutOfFuel`, distinto de `Revert`.
- **Representações**: inteiros como `Z`, com checagem de faixa (checked) e módulo 2ⁿ (`unchecked`);
  mapas por interface abstrata realizada com `Data.Map` na extração; `Z`/`N` → `Integer`.
- **Extração**: só definições simplesmente tipadas na parte executável, para evitar `unsafeCoerce`.

**Teoremas obrigatórios** (sem `Admitted` na branch principal):
1. Correção do interpretador: `interp fuel s = Ok r -> s ⇓ r`.
2. Determinismo da semântica relacional.
3. Segurança de tipos: programa bem tipado termina em sucesso, `Revert` ou `OutOfFuel`, nunca em erro de tipo.
4. Correção do type checker em relação à relação de tipagem.
5. Atomicidade do revert: transação revertida deixa o estado global intacto.
6. Correção da elaboração (ADR 0010): o que a elaboração produz é a elaboração da relação e
   passa no type checker; ela aceita todo programa bem tipado na forma concreta; e cada
   expressão elaborada tem, na forma anotada, o tipo que a tipagem concreta dá a ela.

**Teoremas desejáveis:** completude (`s ⇓ r -> exists fuel, interp fuel s = Ok r`), conservação
de ether, aritmética checked nunca dá wrap.

Conjecturas são testadas com **QuickChick** antes de serem provadas.

**Semântica em papel (F2)** ([ADR 0005](decisoes/0005-semantica-minisol.md)): a Parte II de
`docs/semantica/minisol.tex` define a semântica de passos grandes que a F3 transcreve, com os
teoremas acima enunciados sobre os seus juízos. Storage é uma árvore de valores com ponteiros
como caminhos, memória é um heap com alocação determinística, e as chamadas externas cruzam uma
ABI abstrata. Cada fato de execução usado está confirmado no EVM pelos testes de
`tests/semantica/`, rodados no CI com os geradores legado e via-IR.

**Formalização no fragmento M1 (F3)** ([ADR 0006](decisoes/0006-formalizacao-coq-m1.md)): os
cinco teoremas obrigatórios estão provados sem axiomas para o fragmento do marco M1:
`bool`, `uintN`, `address`, `mapping`, funções e chamadas internas, `require`/`revert`/`assert`,
laços, construtor e transações. A completude do interpretador também está provada, e o
determinismo sai dela. A sintaxe Rocq é a forma anotada da especificação. Os mapas finitos
são realizados com `Data.Map` na extração. O restante do MiniSol entra na F3b, em
incrementos, na ordem do ADR 0006.

**F3b, incremento 1** ([ADR 0009](decisoes/0009-f3b-tipos-valor.md)): `intN`, `bytesM`, os
operadores `-`, `~`, `**`, `<<`, `>>`, `&`, `|` e `^`, as conversões entre inteiros, `bytesM` e
`address`, o acesso a byte e o condicional. Os teoremas continuam provados sem axiomas, e as
definições eficientes de potência e deslocamentos têm lemas de fidelidade à especificação.

**F3b, incremento 2: elaboração em Rocq** ([ADR 0010](decisoes/0010-elaboracao-rocq.md)): a
passagem da forma concreta (`Surface.v`) para a anotada (tipo dos literais, tipo comum,
cálculo das expressões literais, conversões implícitas, modo, nomes) está em `Elab.v`,
provada e extraída. A F5 e a F7 produzem a forma concreta e chamam a elaboração extraída; os
exemplos Haskell já são escritos na forma concreta. Os incrementos seguintes a estendem.

**F3b, incremento 3a** ([ADR 0011](decisoes/0011-f3b-referencias-storage.md)): arrays (fixos e
dinâmicos), structs e enums em storage, ponteiros de storage, `delete`, `push`, `pop`, cópia de
storage para storage e getters de arrays e structs. Os tipos nomeados da forma anotada carregam
a sua definição.

**F3b, incremento 3b** ([ADR 0012](decisoes/0012-f3b-memoria.md)): a memória dentro de uma
transação. O estado dos juízos passa a ser `(heap, σ)`; locais e parâmetros de funções
internas em `memory` (`TMem τ` na forma anotada), construtores de struct, `new T[](n)`, cópias
de storage para memória (explícitas, `EToMem`, inseridas pela elaboração) e de memória para
storage, compartilhamento de referências e `delete` em memória. O invariante de T3 inclui a
boa formação do heap.

**F3b, incremento 3c** ([ADR 0013](decisoes/0013-f3b-abi-valores-profundos.md)): valores
profundos na fronteira da ABI. As transações recebem e devolvem valores profundos (`dval`):
funções públicas e o construtor aceitam parâmetros e retornos em `memory`, os argumentos são
validados componente a componente e alocados no heap, os retornos são lidos de volta, e o
getter de uma struct devolve um campo struct por inteiro. A API `SolPbt.Core.World` e o motor
PBT passam a trabalhar com valores profundos.

**F3b, incremento 4** ([ADR 0014](decisoes/0014-f3b-eventos-erros.md)): eventos e erros
customizados declarados no contrato. `emit` acrescenta ao log da transação os valores
profundos dos argumentos, `revert E(...)` e `require(c, E(...))` revertem com
`Custom(sig, d⃗)`, e `TxSuccess` devolve o log, que a API `World` acumula (`worldLog`,
`lastEvents`). A restrição nova R-INDEXED-REF exclui o único caso em que os geradores divergem
nos eventos: um argumento `indexed` de tipo referência com um irmão que tem efeito.

**F3b, incremento 5** ([ADR 0015](decisoes/0015-f3b-constantes-imutaveis.md)): `constant` e
`immutable`. Uma constante é a sua expressão, avaliada no contexto de cada uso: a elaboração a
substitui antes de elaborar o contrato, e a forma anotada não muda. A elaboração reproduz a
avaliação na compilação que o solc faz das divisões entre constantes (restrição nova
R-CONST-EVAL, um pouco mais rígida). Imutáveis são variáveis de estado marcadas, atribuíveis
só no corpo do construtor; ler uma imutável é `view` (restrição nova R-IMMUT-PURE).

**F3b, incremento 6** ([ADR 0016](decisoes/0016-f3b-modificadores.md)): modificadores. Em vez
da continuação Ψ prevista no ADR 0006, a elaboração expande a cadeia de modificadores no corpo
de cada função e do construtor, com nomes únicos para as locais de cada instância. A forma
anotada ganha só `SMod` (a instância) e `SPlace` (o `_`), em que um `return` encerra só aquela
parte; o juízo de comandos não muda de forma. O contexto de tipagem ganha `k_mod`, e cada
modificador é conferido isoladamente, mesmo sem uso.

**F3b, incremento 7** ([ADR 0017](decisoes/0017-f3b-ether-payable.md)): ether e `payable`.
Saldos nas contas, valor nas transações e no quadro, transferência antes do código e revert
das entradas que não são `payable`; `address payable`, `payable(e)`, `msg.value`,
`address(this)` e `e.balance`; funções e construtor `payable` com as regras do solc para
`msg.value`. O invariante de T3 passa a incluir saldos em `uint256`. A API ganha
`callWith`, `deployWith`, `etherBalance` e `deal`, e o motor PBT gera valores.

**F3b, incremento 8a** ([ADR 0018](decisoes/0018-f3b-chamadas-externas.md)): chamadas externas
de alto nível. O último incremento do ADR 0006 foi dividido: o 8a traz tipos de contrato,
interfaces com assinaturas de funções, `this`, a chamada externa (expressão e comando) com
valor, a chamada de mensagem (despacho por assinatura canônica, tradução ABI com `enc`/`dec`,
getters), o modo estático e a reentrância; o 8b traz `receive`, `fallback`, `try`/`catch` e a
chamada de baixo nível. O quadro passa a ser índice dos juízos, e o programa, parâmetro. O
lema de localidade (`Locality.v`: uma execução só escreve no storage da conta em execução)
mantém o invariante de T3 com chamadas reentrantes e chamadas feitas por um construtor. A
elaboração consulta a interface externa de cada contrato e interface do programa. Exemplo
`examples/Vault.sol`, com um atacante; o motor PBT encontra a reentrância na variante que paga
antes de debitar.

**F3b, incremento 8b** ([ADR 0019](decisoes/0019-f3b-baixo-nivel-try.md)): `receive`, `fallback`,
chamada de baixo nível e `try`/`catch`. O contrato anotado ganha as entradas alternativas, a
chamada de mensagem ganha os dados vazios (regras M5 e M6), e o resultado de uma chamada externa
distingue o revert do chamador da falha do chamado, a única que `try` captura. Transações com um
nome sem entrada executam o `fallback`, e `TxSend` envia ether com dados vazios. Exemplo
`examples/Bank.sol` (da F2), cuja reentrância a partir de `receive` o motor PBT encontra. Com o
8b, a F3b está completa.

| Teorema | Arquivo | Enunciado principal |
|---------|---------|---------------------|
| 1. Correção do interpretador | `Soundness.v` | `interp_tx_sound` |
| 2. Determinismo | `Completeness.v` | `exec_tx_det` (e um por juízo) |
| 3. Segurança de tipos | `TypeSafety.v` | `interp_tx_safe` |
| 4. Correção do type checker | `Typecheck.v` | `typecheck_correct` |
| 5. Atomicidade do revert | `Properties.v` | `tx_revert_atomic` |
| Completude (desejável) | `Completeness.v` | `interp_tx_complete` |
| Checked sem wrap (desejável) | `Values.v` | `checked_no_wrap` |
| 6. Correção da elaboração (ADR 0010) | `Elab.v` | `elab_sound`, `elab_complete`, `elab_exp_typed` |

**Motor PBT mínimo (F8 no M1)** ([ADR 0008](decisoes/0008-motor-pbt-minimo.md)): o pacote
`hs/solpbt-pbt` gera sequências aleatórias de chamadas às funções externas dos contratos, com
atores e argumentos com viés de borda, e confere invariantes Haskell e `assert` (`Panic(0x01)`)
depois de cada chamada. A primeira falha é reduzida a um contraexemplo mínimo. Ele encontra os
bugs plantados em `MyTokenM1SelfTransfer` e `MyTokenM1Unchecked`, e os contraexemplos são
confirmados no EVM. Com o checkpoint feito, o M1 está concluído.

**EDSL tipada (F5)** ([ADR 0020](decisoes/0020-f5-edsl-tipada.md)): o pacote `hs/solpbt-edsl`
escreve contratos em Haskell com um GADT `Exp ctr e l t` (contrato, efeito, lugar e tipo) e
comandos numa mônada indexada pelo contexto, e gera a forma concreta, que a elaboração e o type
checker extraídos conferem. O compilador Haskell confere os tipos, as permissões (`pure`,
`view`, `payable`, `msg.value`), a disciplina de efeitos (R-EFFECTS por construção: chamadas
que alteram o estado são comandos), os lugares atribuíveis, os retornos e o escopo das locais;
a montagem confere o resto (nomes de membros, literais fora da faixa, índices literais, structs
recursivas). Os 14 exemplos estão reescritos na EDSL, com o mesmo comportamento das versões
`SolPbt.Core.Build` em sequências aleatórias; contratos gerados aleatoriamente sempre passam no
type checker, e um corpus de programas mal tipados (`hs/solpbt-edsl/ill-typed/`) é conferido no
CI.

**Pretty-printer (F6)** ([ADR 0021](decisoes/0021-f6-pretty-printer.md)): o pacote
`hs/solpbt-syntax` imprime a forma concreta (`coq/Surface.v`) como Solidity 0.8.x, com os
parênteses da tabela de precedência (confirmada no EVM) e o `else` pendente explícito. Os 14
exemplos da EDSL e um programa com o restante da sintaxe têm golden tests; no CI, eles e 300
contratos aleatórios da EDSL impressos compilam com o `solc` (legado e via-IR), e os testes dos
exemplos no EVM passam contra os exemplos impressos. Compilar os contratos impressos mostrou
duas divergências da elaboração (literais de endereço e literal à esquerda de `bytesM`),
corrigidas no Rocq.

**Parser (F7)** ([ADR 0022](decisoes/0022-f7-parser.md)): `hs/solpbt-syntax` lê arquivos
MiniSol (megaparsec) como a forma concreta, que a elaboração e o type checker extraídos levam à
forma anotada (`loadProgram`). Recursos fora do MiniSol e restrições sintáticas são rejeitados
com o identificador `OUT-*`/`R-*`; `for` e `do`-`while` viram `while` com a mesma execução
(confirmada no EVM); `e.length`, `e.balance`, `e.push(...)` e `e.pop()` são resolvidos pelo tipo
de `e` na elaboração (regras novas em `coq/Elab.v`, com as provas). O que é MiniSol mas ainda não
tem forma em `Surface.v` (na F7: tuplas, valores `string`, declarações de nível de arquivo, nomes
qualificados, tamanho de array dado por constante; todos entraram na F13) é rejeitado
como não suportado ainda. A
propriedade `parse ∘ pretty = id` (módulo uma forma canônica) vale em contratos aleatórios da
EDSL e num gerador da sintaxe toda, e o corpus `tests/minisol` é a suíte de aceitação do
parser.

**Motor PBT (F8)** ([ADR 0023](decisoes/0023-f8-motor-pbt.md)): as sequências também enviam
ether a `receive`/`fallback` e mudam o bloco (`warp`, `roll`, `prevrandao`). O preparo da
campanha é um roteiro registrado (implantações, saldos, chamadas). As funções `invariant_*()` e
`property_*(...)` dos contratos alvo são propriedades em Solidity: as primeiras são conferidas
depois de cada passo, e as segundas são chamadas com argumentos gerados. Um atacante gerado da
interface dos alvos chama as funções deles e reentra uma vez a partir de `receive`/`fallback`.
O contraexemplo é exportado como teste Foundry autocontido, que implanta os contratos nos
endereços do interpretador e falha enquanto o bug existir. O motor encontra, com contraexemplo
mínimo, os bugs plantados no MyToken e a reentrância no banco vulnerável, esta só com o
atacante gerado. No CI, os contraexemplos exportados (`tests/pbt/export`) são executados no EVM
com os dois geradores, cada passo comparado com o interpretador.

**Teste diferencial (F9)** ([ADR 0024](decisoes/0024-f9-teste-diferencial.md)): o pacote
`hs/solpbt-difftest` escreve casos com contratos aleatórios da EDSL (implantados duas vezes) e com
os exemplos (argumentos aleatórios do construtor e o atacante gerado), cada um com uma sequência
aleatória de passos executada no interpretador. A exportação estrita da F8 vira um teste Foundry
que passa se o EVM concorda com o interpretador em cada resultado, nos logs (com os tópicos
calculados pela ABI), nos saldos e nos getters. No CI, 300 programas e 10 sequências de cada
exemplo, com semente nova a cada execução, rodam nos dois geradores. O teste mostrou uma
divergência: o solc avalia na compilação partes de uma divisão (subexpressões constantes do
dividendo, com um divisor constante) que a elaboração não avaliava. A regra foi corrigida em
`coq/Elab.v` (R-CONST-EVAL), e a EDSL deixou de produzir essas formas. Depois disso, rodadas locais
de milhares de casos não mostraram divergências. Os casos que dependem de pré-compilados ou do
gás, que a especificação deixa fora do modelo, são listados à parte.

**CLI (F10)** ([ADR 0025](decisoes/0025-f10-cli.md)): `boitata test arquivo.sol` monta as campanhas
sem roteiro. Cada contrato de teste (com `invariant_*`/`property_*`) é uma raiz, e os contratos
que ele observa chegam pelo construtor: um parâmetro de tipo contrato é uma instância dele, e um de
tipo interface, cada contrato do arquivo que a implementa (uma campanha por escolha). Os demais
argumentos vêm de tags NatSpec `@custom:boitata-*`, do `boitata.toml` ou são gerados a partir da
semente. Invariantes sem retorno, como as do Foundry, também valem. Os contraexemplos são
exportados como testes Foundry, que importam o arquivo testado quando ele está no mesmo projeto. A
GitHub Action (`action.yml`) baixa o binário de uma release (`release.yml`) e escreve o resumo do
job. Os exemplos rodam sem configuração, e a CLI acha os bugs de `tests/pbt` (no CI, com a Action,
e os contraexemplos exportados são conferidos no EVM). A próxima fase é a F11.

**F11a: `keccak256`** ([ADR 0026](decisoes/0026-f11a-keccak256.md)): a F11 foi dividida em três
partes, cada uma com o seu PR: F11a (`keccak256`), F11b (estudos de caso) e F11c (mutação e
comparação com outras ferramentas). O MiniSol aceita `keccak256(abi.encode(...))` e
`keccak256(abi.encodePacked(...))` com argumentos de tipo valor (restrição nova
`R-KECCAK-VALUE` para structs e arrays). O Keccak-256 e a codificação estão em `coq/Keccak.v`,
executáveis e extraídos sem realizadores novos, com vetores de teste provados por cálculo e
confirmados no EVM; os teoremas continuam sem axiomas. O exemplo `examples/CoinFlip.sol`
(cara ou coroa com *commit-reveal*) roda no interpretador com os valores do EVM, e o gerador
da EDSL produz `keccak256`, que entra no teste diferencial. O teste diferencial também achou
uma diferença antiga na atribuição composta: `lv op= e` ganhou forma própria no núcleo, que
avalia `e` antes do lugar, como os dois geradores
([ADR 0027](decisoes/0027-atribuicao-composta.md)).

**F11b: estudos de caso** ([ADR 0028](decisoes/0028-f11b-estudos-de-caso.md)): `case-studies/`
tem três estudos que a CLI roda (`boitata test` no diretório): o BlackJack escrito do zero
(regras essenciais, sorteio com *commit-reveal*, pagamentos em créditos), um ERC-20 sem os
metadados em string e um banco com taxas. Cada arquivo tem uma interface, a versão correta,
variantes com um defeito conhecido cada uma (aleatoriedade do bloco, reentrância, overflow em
`unchecked`, controle de acesso e os defeitos típicos de tokens) e um contrato de teste, e a CLI
roda uma campanha por implementação: as versões corretas passam e as variantes falham, com
contraexemplos de 1 a 3 passos conferidos no EVM nos dois geradores. Um quarto estudo, um cofre
ERC-4626 ([ADR 0036](decisoes/0036-estudo-erc4626.md)), acrescenta o arredondamento e o ataque de
inflação; com ele, são 14 variantes. O orçamento é de 10 000
sequências (`case-studies/boitata.toml`), na ordem do padrão do Echidna. Os exemplos ganharam
contratos de teste com os seus invariantes, e a CLI os confere sem configuração.

**F11c: mutantes e comparação** ([ADR 0029](decisoes/0029-f11c-mutacao-comparacao.md)): o pacote
`solpbt-experiments` gera os mutantes das versões corretas dos estudos (operadores sobre a forma
concreta, filtrados pela elaboração extraída) e, para cada campanha, um harness em Solidity que faz
Echidna, Medusa e Foundry rodarem a mesma campanha do Boitatá: as mesmas implantações (com `prank`
do primeiro ator), as mesmas funções, o atacante gerado e as mesmas propriedades. O driver
`experiments/run.py` roda as quatro ferramentas com cerca de 116 mil chamadas cada (um alvo: o
Medusa passa dele em até 11%) e escreve
`experiments/RESULTADOS.md`. A primeira rodada, com três estudos, mostrou propriedades fracas
para mutação (25% dos 228 mutantes mortos por alguma ferramenta); por decisão do usuário, a F11c
fechou com elas, e o ADR 0029 registrou como fortalecê-las. A revisão veio no
[ADR 0035](decisoes/0035-propriedades-dos-estudos.md): o BlackJack ganhou `invariant_covered`, que
acha o `BlackJackUnchecked` sem esperar um natural, e o Bank expõe quem já depositou, para que
`invariant_solvent` some o saldo de todos, o atacante gerado incluído. O
[ADR 0037](decisoes/0037-ordem-de-grandeza-e-cei.md) deu ao gerador de inteiros do Boitatá um
sorteio de ordem de grandeza (o número de bits, a partir de 2²¹, ou uma potência de 10) e ao
`Gambler` do BlackJack a conferência de que a mesa zera o crédito antes de pagar. Na rodada com
essas mudanças e os quatro estudos, o Boitatá, o Medusa e o Foundry acharam as 14 variantes em
alguma semente, e o Echidna, 13; nas 140 campanhas das variantes (10 sementes), o Boitatá achou o
defeito em todas, o Medusa em 138, o Foundry em 131 e o Echidna em 111, sem falsos positivos nas
versões corretas. Uma campanha correta inteira leva de 2 a 5 s no Boitatá, de 6 a 9 s no
Foundry, de 33 a 87 s no Medusa e de 87 a 271 s no Echidna. Dos 332 mutantes, 108 (33%) morrem
em alguma ferramenta: 104 no Medusa, 102 no Boitatá, 101 no Foundry e 85 no Echidna. Os vivos
mostram sobretudo o limite das propriedades dos estudos, que conferem solvência, conservação e
cobertura, e não o comportamento funcional.

**F12: documentação** ([ADR 0030](decisoes/0030-f12-documentacao.md)): o tutorial
(`docs/tutorial/`) tem duas partes, propriedades em Solidity com a CLI e a EDSL com a API
Haskell. As duas usam um exemplo só, um cofre de poupança com a versão correta, uma reentrância
e uma taxa em `unchecked`. O exemplo é testado no CI pelo pacote `solpbt-tutorial`. Ele confere o
comportamento do exemplo Haskell, a saída da CLI (golden) e que os trechos de código dos textos
são cópias dos arquivos. Os contraexemplos exportados do exemplo são conferidos no EVM. O
relatório de resultados (`docs/RELATORIO.md`) reúne o que foi construído, o que está provado e o
que está só testado, a fidelidade, o desempenho, a comparação com as outras ferramentas e os
limites. A especificação foi revista para o estado final, e o README ficou voltado para quem usa a
ferramenta. Com a F12, as fases do plano estão concluídas; o que segue é o trabalho futuro
(seção 8 e relatório).

**F13: completar o MiniSol no núcleo.** A especificação descreve recursos que o núcleo Rocq ainda
não tinha, e o parser os rejeitava como "não suportados ainda". A F13 os acrescenta em
incrementos, como os da F3b (Rocq, provas, extração, parser, EDSL e um exemplo confirmado no
EVM): F13a, `string`; F13b, tuplas; F13c, declarações de nível de arquivo e nomes qualificados;
F13d, tamanho de array dado por constante e os itens pequenos.

**F13a: `string`** ([ADR 0031](decisoes/0031-f13a-string.md)): na forma anotada, `string` é um tipo
valor imutável (`TString`, valores com a sequência de bytes). Uma local `string memory` e uma
variável de estado têm o mesmo tipo, e ler uma string em storage dá o valor. Isso coincide com a
Parte II porque nada altera uma string e porque não há ponteiros `string storage` (restrição nova
R-STRING-STORAGE). As mensagens de `require` e `revert` são expressões `string`, e
`catch Error(string memory x)` liga a mensagem. Literais convertem para `string` só se forem UTF-8
bem formado, como no solc, e para `bytesM` se couberem. `string` é chave de mapeamento, campo,
elemento de array, parâmetro e retorno de funções públicas e argumento de eventos e erros
(inclusive `indexed`). Os teoremas continuam sem axiomas. A EDSL ganhou `Str`, e o motor gera,
reduz e exporta strings. O exemplo `examples/Profiles.sol` foi confirmado no EVM
(`ExamplesF13.t.sol`), e o `examples/MyToken.sol` passa a rodar.

**F13b: tuplas** ([ADR 0032](decisoes/0032-f13b-tuplas.md)): funções com vários retornos, `return`
de tupla e desestruturação em declarações e atribuições, a partir de tuplas e de chamadas internas
e externas, com componentes omitidos. No núcleo, `SCall` e `SExt` ligam os retornos a locais
novas. A forma anotada não tem expressão de tupla: a elaboração escreve a desestruturação e o
`return` de tupla com locais ocultas, avaliadas antes de qualquer gravação, como no solc.
Restrição nova R-TUPLE-REF: numa atribuição a partir de uma tupla, só componentes de tipo valor
sem `string`, porque o solc grava da direita para a esquerda e lê a origem em storage na
gravação, e os geradores divergem com origem em storage e alvo em memória. Os teoremas continuam
sem axiomas. A EDSL ganhou `rets`, `callTup`, `extTup` e `assignTup`, e o gerador aleatório gera
tuplas. O exemplo `examples/Pool.sol` foi confirmado no EVM (`ExamplesF13.t.sol`).

**F13c: declarações de nível de arquivo e nomes qualificados**
([ADR 0033](decisoes/0033-f13c-nivel-de-arquivo.md)): structs, enums, eventos e erros de nível de
arquivo, interfaces que declaram structs, enums, eventos e erros, e nomes qualificados `D.T`
(tipos, `D.E.V`, `D.S(...)`, `emit`, `revert` e `require` com erro). Na forma concreta, o programa
ganha as declarações de nível de arquivo, e um nome qualificado é um identificador com ponto. O
núcleo não muda, exceto pela assinatura de um erro, que usa o nome simples. Antes de elaborar um
contrato, a elaboração lhe dá as declarações que ele vê, com nomes canônicos (`C.S` para as do
contrato `C`, o nome simples para as de nível de arquivo), e assim structs e enums passam de um
contrato a outro nas chamadas externas. Os teoremas continuam sem axiomas. A EDSL ganhou structs e
enums de nível de arquivo (`StructScope`, `EnumScope`), `fileEvent` e `fileError`; só os de nível
de arquivo passam a outro contrato. O exemplo `examples/Market.sol` foi confirmado no EVM
(`ExamplesF13.t.sol`).

**F13d: tamanho de array por constante e os itens pequenos**
([ADR 0034](decisoes/0034-f13d-tamanhos-e-itens-pequenos.md)): o tamanho de um array fixo dado
por uma expressão constante (literais, constantes e operadores, como no solc), avaliado pela
elaboração com a avaliação das partes de uma divisão (R-CONST-EVAL); `b.length` de `bytesM`,
escrito na forma anotada como `(b == 0) ? M : M`, que avalia `b` uma vez; e o resultado de uma
chamada de baixo nível numa variável de estado, gravado depois da chamada por uma local oculta. O
núcleo não muda, e os teoremas continuam sem axiomas. A regra de ordem do solc (a constante de um
tamanho é declarada antes do uso) fica no parser, e o pretty-printer escreve as constantes
primeiro. A EDSL ganhou `bytesLen` e `lowCallIntoState`. O exemplo `examples/Ring.sol` foi
confirmado no EVM (`ExamplesF13.t.sol`). Com a F13d, todo o MiniSol da especificação está no
núcleo, e `pendingCases` ficou vazio.

**Base de confiança (sem prova):** kernel do Coq, extração (inclusive os `import`s que o
`coq/Makefile` acrescenta ao arquivo extraído), GHC, realizadores de `ExtrSolPbt.v` (mapas,
comparações e divisão de inteiros), e o Haskell fora do núcleo (EDSL, parser, pretty-printer,
motor PBT), coberto por testes.

## 4. Escopo do MiniSol

**Incluído:** `bool`, `uintN`/`intN` (8..256), `address`/`address payable`, `bytesN`; `mapping`,
arrays fixos e dinâmicos, `struct`, `enum`; variáveis de estado; funções com visibilidade
(`public`/`external`/`internal`/`private`) e mutabilidade (`view`/`pure`/`payable`); `constructor`;
modificadores; `require`/`revert`/`assert`, erros customizados; `unchecked`; eventos e `emit`;
`msg.sender`/`msg.value`/`block.timestamp`/`block.number`/`block.prevrandao`; saldos em ether;
chamadas externas entre contratos, `receive`/`fallback`, `call{value:}`, propagação de revert e
`try/catch`; laços.

**Fora:** ver seção 8. O parser rejeita recursos fora do escopo com mensagem clara.

**Refinamento na F1** ([ADR 0004](decisoes/0004-especificacao-minisol.md)): a especificação
completa (gramática, sintaxe abstrata, tipos, regras de tipagem e restrições) está em
`docs/semantica/minisol.tex`. Ela acrescenta `string` opaca, `constant`, `immutable`,
interfaces sem herança, declarações de nível de arquivo, tuplas e `type(T).min/max`; exclui
`send`/`transfer` (obsoletos); e impõe uma disciplina de efeitos (`R-EFFECTS`) que torna a
semântica independente da ordem de avaliação, que o Solidity não especifica. Todo programa
MiniSol compila no solc com os dois geradores de código (legado e via-IR) e tem a mesma
semântica nos dois. O corpus `tests/minisol/`, conferido no CI contra o solc, registra os casos
aceitos e os rejeitados.

Correções em relação à monografia: as definições de visibilidade da seção 2.3.2 estão erradas
(seguir a documentação oficial); a EDSL restringe valores a tipos Solidity (`SolType a`);
inteiros são de 256 bits, não `Int`.

## 5. Fases

**Marco M1: fatia vertical** (F0–F4 e F8 em versão mínima): `uint256`, `mapping`, `require`,
funções, uma transação → Coq (relacional + funcional + correção) → extração → interpretador →
PBT simples sobre o MyToken.
**Checkpoint de desempenho no M1:** medir transações/s do interpretador extraído no MyToken
contra um limite definido na F0. Se ficar abaixo, migrar para a arquitetura B (interpretador
Haskell escrito à mão, com o extraído como oráculo diferencial). Nada se perde na troca.
**Resultado do checkpoint (2026-11-24, [ADR 0003](decisoes/0003-limite-desempenho-m1.md)):** cerca
de 194 000 tx/s, contra o limite de 1 000. O projeto segue com a arquitetura A, e o CI falha se o
benchmark ficar abaixo de 5 000 tx/s. O M1 está concluído; a próxima fase é a F3b.

| Fase | Entregável | Pronto quando |
|------|------------|---------------|
| F0 Setup | Repo, toolchain (GHC 9.x, cabal, Rocq/Coq + QuickChick, solc, Foundry), CI GitHub Actions (Coq + extração + Haskell); limite de desempenho do M1 | CI verde num "hello world" extraído |
| F1 Especificação MiniSol | Gramática + regras de tipos | Cobre o escopo da seção 4 |
| F2 Semântica em papel | LaTeX: expressões, comandos, chamadas internas/externas, transações, revert atômico, ether, eventos | Exemplos (Adoption, MyToken, Bank) derivados à mão |
| F3 Formalização Coq | Sintaxe, tipagem, type checker, semântica relacional, interpretador com fuel, teoremas obrigatórios, `Extract.v`. Em dois incrementos: fragmento M1, e F3b após o checkpoint ([ADR 0006](decisoes/0006-formalizacao-coq-m1.md); tipos valor: [ADR 0009](decisoes/0009-f3b-tipos-valor.md); elaboração: [ADR 0010](decisoes/0010-elaboracao-rocq.md); storage: [ADR 0011](decisoes/0011-f3b-referencias-storage.md); memória: [ADR 0012](decisoes/0012-f3b-memoria.md); fronteira da ABI: [ADR 0013](decisoes/0013-f3b-abi-valores-profundos.md); eventos e erros: [ADR 0014](decisoes/0014-f3b-eventos-erros.md); constantes e imutáveis: [ADR 0015](decisoes/0015-f3b-constantes-imutaveis.md); modificadores: [ADR 0016](decisoes/0016-f3b-modificadores.md); ether e `payable`: [ADR 0017](decisoes/0017-f3b-ether-payable.md); chamadas externas: [ADR 0018](decisoes/0018-f3b-chamadas-externas.md); baixo nível e `try`: [ADR 0019](decisoes/0019-f3b-baixo-nivel-try.md)) | `coqc` sem `Admitted` nos teoremas obrigatórios |
| F4 Core Haskell | Wrappers sobre o extraído, estado global, API de execução ([ADR 0007](decisoes/0007-api-execucao.md)) | Testes unitários Adoption/MyToken passam (versões M1) |
| F5 EDSL tipada | GADTs + DataKinds, combinadores, geração da forma concreta (elaborada pelo código extraído, [ADR 0010](decisoes/0010-elaboracao-rocq.md); [ADR 0020](decisoes/0020-f5-edsl-tipada.md)) | Programas mal tipados não compilam; propriedade: todo programa da EDSL passa no type checker extraído |
| F6 Pretty-printer | Forma concreta → Solidity 0.8.x ([ADR 0021](decisoes/0021-f6-pretty-printer.md)) | Golden tests; todo código gerado compila com `solc` no CI |
| F7 Parser | `.sol` (MiniSol) → forma concreta → elaboração e type checker extraídos → Core; erros claros fora do escopo ([ADR 0022](decisoes/0022-f7-parser.md)) | Propriedade: parse ∘ pretty = id |
| F8 Motor PBT | Geradores com viés de borda; sequências de tx com vários atores e contratos atacantes; ambiente variável; shrinking de sequências; `invariant_*` em Solidity e API Haskell; export do contraexemplo como teste Foundry. Versão mínima no M1 ([ADR 0008](decisoes/0008-motor-pbt-minimo.md)); completa: [ADR 0023](decisoes/0023-f8-motor-pbt.md); geração guiada por novidade, testada sem ganho: [ADR 0039](decisoes/0039-geracao-guiada-por-novidade.md) | Encontra bugs plantados em MyToken/Bank com contraexemplo mínimo |
| F9 Teste diferencial (CI) | Gerador de programas MiniSol bem tipados; resultado do interpretador → teste Foundry → `forge test` ([ADR 0024](decisoes/0024-f9-teste-diferencial.md)) | N mil programas sem divergência (ou divergências documentadas) |
| F10 CLI | `boitata test arquivo.sol`, arquivo de config, GitHub Action ([ADR 0025](decisoes/0025-f10-cli.md)); argumentos de construtor gerados novos a cada sequência ([ADR 0040](decisoes/0040-argumentos-de-construtor.md)) | Roda os exemplos sem configuração manual |
| F11 Estudos de caso e experimentos | F11a: `keccak256` ([ADR 0026](decisoes/0026-f11a-keccak256.md)). F11b ([ADR 0028](decisoes/0028-f11b-estudos-de-caso.md)): BlackJack (correto com commit-reveal; variantes: aleatoriedade via timestamp/prevrandao, reentrância no pagamento, overflow em `unchecked`, controle de acesso); ERC-20; Bank; cofre ERC-4626 ([ADR 0036](decisoes/0036-estudo-erc4626.md)). F11c ([ADR 0029](decisoes/0029-f11c-mutacao-comparacao.md)): testes de mutação; comparação com Echidna/Foundry/Medusa (`experiments/RESULTADOS.md`); propriedades e gerador revistos ([ADR 0035](decisoes/0035-propriedades-dos-estudos.md), [ADR 0037](decisoes/0037-ordem-de-grandeza-e-cei.md)) | Tabela: mutantes mortos, tempo até falha, tamanho do contraexemplo |
| F12 Documentação | README, tutorial (EDSL e `invariant_*`), semântica, relatório de resultados ([ADR 0030](decisoes/0030-f12-documentacao.md); `docs/tutorial/`, `docs/RELATORIO.md`) | Tutorial com exemplo e trechos conferidos no CI; relatório com os números medidos |
| F13 MiniSol completo no núcleo | F13a: `string` ([ADR 0031](decisoes/0031-f13a-string.md)); F13b: tuplas ([ADR 0032](decisoes/0032-f13b-tuplas.md)); F13c: declarações de nível de arquivo ([ADR 0033](decisoes/0033-f13c-nivel-de-arquivo.md)); F13d: tamanho de array por constante ([ADR 0034](decisoes/0034-f13d-tamanhos-e-itens-pequenos.md)) | Os casos do corpus saem de `pendingCases`, com os teoremas sem `Admitted` e um exemplo confirmado no EVM por incremento |

## 6. Riscos

- **Interpretador extraído lento para PBT.** Mitigação: checkpoint no M1 e saída para a arquitetura B.
  No checkpoint, o interpretador rodou cerca de 194 000 tx/s (arquitetura A mantida). O risco que
  resta é a F3b encarecer cada transação, e o piso de 5 000 tx/s no CI vigia isso.
- **Esforço das provas com chamadas entre contratos** (recursão mútua, fuel, rollback).
  Mitigação: M1 sem chamadas externas; provas podem atrasar em branches de trabalho.
- **Semântica divergente do Solidity real.** Mitigação: teste diferencial contínuo no CI (F9).
- **Escopo limitado ao MiniSol** reduz o uso no dia a dia. Mitigação: mensagens claras para
  recursos não suportados; backend EVM planejado como trabalho futuro.
- **Sobreposição com Echidna/Foundry/Medusa.** Diferencial: motor com semântica provada,
  EDSL tipada e validação diferencial do modelo.

## 7. Ambiente de desenvolvimento

Desenvolvimento no **Claude Code** (terminal local), com o repositório no GitHub como fonte da
verdade. O workspace em nuvem do claude.ai não alcança Hackage, opam, o cache do Nix nem os
binários do `solc`. Este plano fica no projeto "Solidity-Ethereum-Mono1" do claude.ai e em
`docs/PLANO.md` no repositório.

O CI roda nos runners do GitHub ou, com a variável do repositório `CI_RUNNER`, em runners
auto-hospedados num servidor Ubuntu preparado por `scripts/setup-ci-runner.sh`
([ADR 0038](decisoes/0038-ci-auto-hospedado.md)). O binário da release é compilado num contêiner
Ubuntu 22.04, por `scripts/build-release.sh` ([ADR 0041](decisoes/0041-release-em-conteiner.md)).

## 8. Trabalho futuro

Backend EVM (via hevm) para contratos fora do MiniSol; herança; bibliotecas; assembly inline;
`delegatecall`; criação de contratos por contrato; gas exato; ABI encoding no interpretador.

## 9. Questões resolvidas na F0

- **Coq 8.x ou Rocq 9.x:** Rocq 9.1 + QuickChick 2.2.0 (9.2+ bloqueado pelo `coq-simple-io` publicado). Versões de toda a toolchain em
  [ADR 0001](decisoes/0001-toolchain.md).
- **Limite de desempenho do checkpoint do M1:** 1 000 tx/s no MyToken, com a metodologia
  definida em [ADR 0003](decisoes/0003-limite-desempenho-m1.md). O limite foi confirmado no fim do
  M1 e a medição deu cerca de 194 000 tx/s, então a arquitetura A foi mantida.
- **Extração:** o código extraído não é versionado; os realizadores do projeto ficam em
  `coq/ExtrSolPbt.v` ([ADR 0002](decisoes/0002-extracao.md)).

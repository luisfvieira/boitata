# Relatório de resultados

Este relatório fecha o projeto (F0–F12). Ele diz o que foi construído, o que está provado e o
que está só testado, e o que as medições mostram. Compara os resultados com o objetivo da
monografia de origem e lista os limites e o trabalho futuro. Os detalhes de cada decisão estão
nos [ADRs](decisoes/). O método e as tabelas completas dos experimentos estão no
[ADR 0029](decisoes/0029-f11c-mutacao-comparacao.md) e em
[`experiments/RESULTADOS.md`](../experiments/RESULTADOS.md).

Os números são de dezembro de 2026, na versão desta fase, e foram medidos na máquina de
desenvolvimento. Os experimentos da seção 6 foram refeitos em 10 de dezembro de 2026, com os
quatro estudos de caso, as propriedades do ADR 0035 e o gerador de inteiros e a conferência do
BlackJack do ADR 0037.

## 1. Objetivo

A monografia de origem (L. F. L. A. Vieira, UFOP, 2018) propôs avaliar a eficácia de testes
baseados em propriedades, no estilo do QuickCheck, para encontrar falhas em contratos Solidity.
O meio seria uma EDSL Haskell tipada, uma semântica operacional formal com interpretador, um
gerador de código Solidity e a integração com o QuickCheck. Contratos movimentam valores altos e
não mudam depois de publicados, e a verificação formal exige especialistas. Testes com
propriedades ficam no meio do caminho: o desenvolvedor escreve o que deve valer, e a ferramenta
procura um contraexemplo.

O projeto atualizou a proposta para o ecossistema atual. As decisões estão no
[plano](PLANO.md):
- uma ferramenta útil no dia a dia (D1), com o Solidity 0.8.x (D2);
- propriedades escritas em Solidity, além da API Haskell (D7);
- **o Rocq como fonte da verdade (D9).** A sintaxe, os tipos, a semântica e o interpretador são
  definidos em Rocq e extraídos para Haskell, então o código que roda é o código provado;
- teste diferencial contra o `solc` e o EVM para conferir a fidelidade do modelo (D13).

## 2. O que foi construído

| Componente | Onde | Tamanho | Como é conferido |
|---|---|---|---|
| Especificação do MiniSol: sintaxe, tipos, restrições e semântica operacional | [`docs/semantica/`](semantica/minisol.tex) | 3 130 linhas de LaTeX | Corpus de 306 casos no `solc` 0.8.39; 242 testes de execução no EVM, nos dois geradores |
| Formalização: sintaxe, tipagem, type checker, elaboração, semântica relacional, interpretador, Keccak-256 e teoremas | [`coq/`](../coq/) | 17 213 linhas de Rocq, 349 teoremas e lemas | `make -C coq`, sem `Admitted` e sem axiomas; QuickChick |
| Núcleo extraído e API de execução | [`hs/solpbt-core`](../hs/solpbt-core/) | 19 261 linhas extraídas e 6 066 escritas | 274 testes; benchmark com piso no CI |
| EDSL tipada | [`hs/solpbt-edsl`](../hs/solpbt-edsl/) | 8 040 linhas | 19 testes; 47 programas mal tipados que não compilam |
| Parser e pretty-printer | [`hs/solpbt-syntax`](../hs/solpbt-syntax/) | 3 905 linhas | 401 testes (golden, ida e volta, corpus); o Solidity impresso compila no `solc` |
| Motor PBT e exportação para o Foundry | [`hs/solpbt-pbt`](../hs/solpbt-pbt/) | 4 083 linhas | 127 testes; contraexemplos exportados conferidos no EVM |
| Teste diferencial | [`hs/solpbt-difftest`](../hs/solpbt-difftest/) | 256 linhas | 300 programas novos a cada execução do CI, nos dois geradores |
| Linha de comando e GitHub Action | [`hs/solpbt-cli`](../hs/solpbt-cli/), [`action.yml`](../action.yml) | 1 117 linhas | 29 testes (golden dos exemplos e dos estudos de caso) |
| Estudos de caso | [`case-studies/`](../case-studies/) | 4 estudos, 14 variantes | Golden da CLI; contraexemplos exportados no EVM |
| Experimentos | [`hs/solpbt-experiments`](../hs/solpbt-experiments/), [`experiments/`](../experiments/) | 980 linhas | 4 testes; 2 048 execuções registradas |
| Tutorial | [`docs/tutorial/`](tutorial/), [`hs/solpbt-tutorial`](../hs/solpbt-tutorial/) | 2 partes | 12 testes: o exemplo, a saída da CLI e os trechos dos textos |

Ao todo, `cabal test all` roda 867 testes Haskell. O CI roda também:
- as provas e a extração;
- os testes QuickChick;
- o corpus e os testes de execução no `solc` e no EVM;
- o Solidity impresso no `solc` e no EVM;
- os contraexemplos exportados no EVM;
- o teste diferencial;
- o benchmark;
- a especificação em LaTeX.

## 3. O que está provado e o que está testado

**Provado em Rocq**, sem `Admitted` e sem axiomas, para todo o MiniSol da especificação:

| Teorema | Enunciado | Arquivo |
|---|---|---|
| T1 | Correção do interpretador: um resultado do interpretador é uma derivação da semântica relacional | `Soundness.v` |
| T2 | Determinismo da semântica relacional (sai da completude) | `Completeness.v` |
| — | Completude do interpretador: toda derivação é alcançada com fuel suficiente | `Completeness.v` |
| T3 | Segurança de tipos: um programa bem tipado num estado bem formado nunca fica preso, e o estado continua bem formado | `TypeSafety.v` |
| T4 | Correção do type checker em relação às regras de tipagem | `Typecheck.v` |
| T5 | Atomicidade do revert: uma transação ou chamada revertida não muda o estado | `Properties.v` |
| — | Correção da elaboração da forma concreta para a anotada, nos dois sentidos | `Elab.v` |

A localidade (um chamado só escreve no storage da própria conta) é um lema de T3
(`Locality.v`). As definições eficientes de potência, deslocamentos e dobra de literais têm
lemas de fidelidade às definições da especificação (`Values.v`, `Elab.v`).

**Testado com QuickChick, não provado:**
- que a aritmética checked nunca dá a volta;
- que o resultado não depende do fuel, desde que ele baste;
- que programas aleatórios bem tipados nunca ficam presos (T3, também provado).

A conservação de ether e a independência da ordem de avaliação não foram provadas. A
independência é exercitada pelo teste diferencial, que compara a ordem do interpretador com a
dos dois geradores do `solc`.

**Testado, sem prova:**
- **Fidelidade ao Solidity real.** É testada pelo corpus, pelos testes de execução e pelo teste
  diferencial (seção 4). As provas garantem que o interpretador segue a especificação; elas não
  garantem que a especificação segue o `solc`.
- **Partes Haskell fora do núcleo.** O motor PBT, os geradores, o shrinking, a exportação, o
  parser, o pretty-printer, a EDSL e a CLI são cobertos por testes e por propriedades:
  - todo programa da EDSL passa no type checker extraído;
  - ler o programa impresso devolve o mesmo programa;
  - todo programa impresso compila;
  - todo contraexemplo exportado falha no EVM.

**Base de confiança:**
- o kernel do Rocq;
- a extração e os realizadores de `coq/ExtrSolPbt.v`, que trocam os mapas finitos por `Data.Map`
  e os inteiros por `Integer`;
- o GHC;
- o código Haskell que chama o núcleo, restrito à API `SolPbt.Core.World`, que garante as
  hipóteses dos teoremas: o programa foi aceito pelo type checker, e o estado só muda por
  transações.

## 4. Fidelidade ao Solidity

O MiniSol é um subconjunto **fiel** (princípio P1): todo programa aceito compila no `solc`
0.8.39, com o gerador legado e com o via-IR, e tem a mesma semântica nos dois. Onde o Solidity
não especifica a ordem de avaliação, a disciplina de efeitos (`R-EFFECTS`) rejeita os programas
em que a ordem mudaria o estado.

- **Corpus** ([`tests/minisol/`](../tests/minisol/)): 306 casos. São 46 aceitos, 65 rejeitados
  por uma restrição do MiniSol, 22 fora do escopo e 173 com erro de tipo. Cada caso declara o que
  o `solc` faz, e o CI confere.
- **Fatos de execução** ([`tests/semantica/`](../tests/semantica/)): 242 testes Foundry, nos dois
  geradores. A especificação cita cada teste pelo nome.
- **Teste diferencial** ([ADR 0024](decisoes/0024-f9-teste-diferencial.md)): contratos aleatórios
  da EDSL e os exemplos, com sequências aleatórias, viram testes Foundry. Eles comparam no EVM
  cada resultado, os logs, os saldos e os getters. As rodadas locais da F9 somaram 7 000
  programas e 177 mil passos, sem divergência. O CI testa 300 programas novos a cada execução.
- **Divergências encontradas e corrigidas na fonte, no Rocq:**
  - a avaliação na compilação das partes de uma divisão (`R-CONST-EVAL`,
    [ADR 0024](decisoes/0024-f9-teste-diferencial.md));
  - a ordem da atribuição composta: os dois geradores avaliam o lado direito antes do lugar, e o
    interpretador relatava outra falha quando os dois falhavam
    ([ADR 0027](decisoes/0027-atribuicao-composta.md)).
- **Diferenças deliberadas** (seção "O que o modelo não cobre" da especificação):
  - gás (o interpretador usa fuel);
  - o limite de profundidade de chamadas;
  - a codificação ABI em bytes;
  - os dados de revert quando duas subexpressões falham, só no gerador legado;
  - alocações grandes demais para o gás;
  - pré-compilados, nonces e tópicos dos eventos.

## 5. Desempenho

O checkpoint do marco M1 ([ADR 0003](decisoes/0003-limite-desempenho-m1.md)) decidia entre
rodar o interpretador extraído (arquitetura A) e escrever um interpretador à mão, com o extraído
como oráculo (arquitetura B). O limite era 1 000 transações por segundo no MyToken. A medição
deu cerca de 194 mil no M1. Hoje, com todo o MiniSol, dá cerca de 159 mil
(`cabal bench solpbt-core-bench`), e o CI falha abaixo de 5 000. A arquitetura A ficou. O código
que roda é o extraído, sem um interpretador paralelo.

Numa campanha, o interpretador extraído, com o Keccak-256 também extraído, foi mais rápido que
o EVM das outras ferramentas (seção 6). A campanha correta inteira de um estudo de caso, com
cerca de 116 mil chamadas, levou de 2 a 5 s no Boitatá e de 6 a 9 s no Foundry, com um worker.

## 6. Eficácia em achar defeitos

### Estudos de caso

Os estudos de caso ([ADR 0028](decisoes/0028-f11b-estudos-de-caso.md)) foram escritos para o
projeto. São quatro:
- um BlackJack com sorteio por *commit-reveal*;
- um ERC-20;
- um banco com taxa;
- um cofre ERC-4626 ([ADR 0036](decisoes/0036-estudo-erc4626.md)).

Cada um tem a versão correta, variantes com um defeito conhecido cada e um contrato de teste com
as propriedades. Os defeitos são aleatoriedade do bloco, reentrância no pagamento, overflow em
`unchecked`, controle de acesso, allowance infinita, transferência para si mesmo, arredondamento a
favor do usuário e o ataque de inflação do cofre. Com a semente do golden, o Boitatá passa nas
quatro versões corretas e acha as 14 variantes. Os contraexemplos têm de 1 a 3 passos, e cada um,
exportado, falha no EVM.

### Comparação com Echidna, Medusa e Foundry

A F11c ([ADR 0029](decisoes/0029-f11c-mutacao-comparacao.md)) rodou as quatro ferramentas nas
mesmas campanhas, nos quatro estudos, com as propriedades do
[ADR 0035](decisoes/0035-propriedades-dos-estudos.md) e do
[ADR 0037](decisoes/0037-ordem-de-grandeza-e-cei.md). Um harness em Solidity, gerado da campanha
do Boitatá, refaz as mesmas implantações, as mesmas funções, o atacante gerado e as mesmas
propriedades. O orçamento é de cerca de 116 mil chamadas, com um worker, em 10 sementes. É um
alvo, não um número exato: o Echidna e o Foundry fazem 116 010 chamadas, o Boitatá de 114 485 a
117 281, e o Medusa passa do limite e faz de 116 025 a 128 593 (ADR 0029).

| | Boitatá | Medusa | Echidna | Foundry |
|---|---|---|---|---|
| Variantes achadas em pelo menos uma semente (de 14) | 14 | 14 | 13 | 14 |
| Campanhas que acharam o defeito (14 variantes × 10 sementes) | 140 | 138 | 111 | 131 |
| Falsos positivos nas versões corretas | 0 | 0 | 0 | 0 |
| Campanha correta inteira | 1,8–5,2 s | 33–87 s | 87–271 s | 6–9 s |
| Mutantes mortos (de 332) | 102 | 104 | 85 | 101 |

- **Onde cada uma falhou.**
  - O Boitatá achou as 14 variantes em todas as sementes.
  - O Medusa achou a allowance infinita e o saque que arredonda a favor do usuário em 9 de 10.
  - O Foundry achou o cofre sem o deslocamento virtual em 7 de 10 e a reentrância e o overflow do
    BlackJack e a allowance infinita em 8.
  - O Echidna não achou a allowance infinita em nenhuma semente e achou as três variantes do cofre
    em 3, 4 e 7 de 10.
- **Propriedades mais fortes.** A invariante de cobertura do BlackJack e a solvência que soma
  todos os depositantes do banco (ADR 0035) fizeram as quatro ferramentas acharem a reentrância
  do banco e o overflow do BlackJack em todas as sementes. Antes, o Boitatá os achava em 8 de 10
  cada, e o Foundry não achava o overflow em nenhuma. Nas 11 variantes dos três estudos antigos, o
  Boitatá foi de 106 para 109, o Medusa de 103 para 107, o Foundry de 92 para 103 e o Echidna de 95
  para 97.
- **Gerador e checks-effects-interactions.** O gerador de inteiros do Boitatá passou a sortear
  também a ordem de grandeza, e o `Gambler` do BlackJack confere que a mesa zera o crédito antes
  de pagar (ADR 0037). Com isso, o Boitatá achou a reentrância do BlackJack nas 10 sementes (antes,
  9) e matou o mutante que só quebra com um depósito da ordem de 10³⁵, que antes só o Foundry
  matava.
- **Chamadas até a detecção.** O Boitatá precisa de menos chamadas nos defeitos rasos, porque as
  sequências começam curtas. No `BlackJackBlockRandom`, foram 156 contra 1 324 do Foundry. O
  Foundry, guiado por cobertura, precisa de menos em vários defeitos de vários passos. No
  `VaultOpenRedeem`, foram 953 contra 41 492.
- **Tamanho do contraexemplo.** É o mesmo nas quatro ferramentas (1 a 3 passos), com diferenças de
  um passo em duas variantes do BlackJack.
- **Mutantes.** As ferramentas mataram 108 dos 332 mutantes (33%) juntas. O Medusa matou 4 que
  nenhuma outra matou, cada um na sua única execução, e o Boitatá perdeu 6 que alguma outra matou.
  Em outras 10 sementes, o Boitatá mata três desses seis. Dos outros três, dois comparam endereços
  com `>` no lugar de `!=` e dependem da ordem dos endereços, que muda entre as ferramentas, e um
  `reveal` com a fase negada é raro em todas: só o Medusa o matou nesta rodada, e nenhuma
  ferramenta na anterior.

**O que os mutantes medem.** Os 224 sobreviventes mostram sobretudo o limite das propriedades
dos estudos, não das ferramentas. Os contratos de teste conferem solvência, conservação,
controle de acesso, cobertura das apostas e imprevisibilidade, não o comportamento funcional. Um
`deposit` que não credita o saldo mantém o banco solvente. O ADR 0029 descreve o caminho para
propriedades funcionais.

## 7. Uso

- **Sem configuração.** `boitata test arquivo.sol` monta as campanhas pela convenção de
  implantação: os contratos de teste são as raízes, as dependências vêm pelo construtor, e cada
  implementação de uma interface ganha uma campanha. O atacante gerado procura reentrâncias sem
  que o usuário escreva um. Tags NatSpec e o `boitata.toml` cobrem os argumentos e o orçamento.
- **Contraexemplos reproduzíveis.** A semente reproduz a execução. O contraexemplo vira um teste
  Foundry que importa o arquivo do usuário e falha enquanto o defeito existir.
- **CI.** Uma GitHub Action roda a CLI, escreve o resumo e envia os contraexemplos. Ela baixa o
  binário da release. A primeira release (`v0.1.0`) foi publicada em 1º de dezembro de 2026, e a
  `v0.2.0` traz a F13 (todo o MiniSol no núcleo). A `v0.2.1` melhora o gerador, varia os argumentos
  de construtor entre as sequências e corrige os códigos de saída da CLI. A `v0.3.0` troca o nome
  da ferramenta, antes `solpbt`, para Boitatá ([ADR 0042](decisoes/0042-nome-boitata.md)).
- **Haskell.** A EDSL recusa na compilação Haskell os programas que o type checker extraído
  recusaria: tipos, permissões, efeitos e escopo. A API dá invariantes sobre o estado inteiro e
  roteiros de preparo.
- **Documentação.** O [tutorial](tutorial/) cobre os dois caminhos com um exemplo testado no CI.

## 8. Limites e ameaças à validade

- **O escopo é o MiniSol.** Herança, `import`, bibliotecas, `assembly`, `new` e `delegatecall`
  ficam de fora. Um contrato real costuma usar algum deles, então o Boitatá não roda a maior parte
  do código publicado sem adaptação. Os estudos de caso foram escritos para o MiniSol. As outras ferramentas rodam o EVM e não têm esse limite.
- **Os estudos são pequenos e foram escritos pelo autor.** Os defeitos plantados são conhecidos e
  as propriedades foram escritas sabendo deles. A comparação mede as ferramentas nesses
  contratos, não em contratos de produção.
- **As propriedades são fracas para mutação** (seção 6). A nota de mutação mede as propriedades
  tanto quanto as ferramentas.
- **A comparação tem vieses conhecidos** (ADR 0029):
  - nas outras ferramentas, cada passo passa pelo harness, com um `prank` e uma chamada a mais;
  - o orçamento é igual em chamadas, não em tempo, e só aproximado: o Medusa fez até 11% mais
    chamadas que as outras;
  - o Medusa não aceita semente;
  - as configurações das ferramentas foram as padrão, com um worker;
  - tudo rodou numa máquina só.
- **O motor não é provado.** Um bug no gerador ou no shrinking pode esconder um defeito. A
  exportação no EVM confere os contraexemplos encontrados, não os que faltaram.
- **A fidelidade é testada, não provada.** O teste diferencial cobre o que os geradores produzem.
  Funções `payable` e implantações dentro das sequências vêm só dos exemplos.
- **Os experimentos não rodam no CI.** Uma mudança no motor, nos geradores, na convenção ou no
  harness invalida os números da seção 6 até uma nova rodada.

## 9. Conclusão

A pergunta da monografia era se testes baseados em propriedades são eficazes para achar falhas
em contratos Solidity. Nos estudos de caso, sim. Com as mesmas propriedades e cerca de 116 mil
chamadas, o Boitatá, o Medusa e o Foundry acharam os 14 defeitos plantados em alguma semente, e o
Echidna, 13. A diferença está na frequência: o Boitatá achou o defeito nas 140 campanhas, um
pouco mais que o Medusa (138, com até 11% mais chamadas) e mais que o Foundry (131) e o Echidna
(111). Ele matou quase tantos mutantes quanto o Medusa (102 contra 104 de 332). Os
contraexemplos ficaram do mesmo tamanho, e a campanha rodou mais rápido. O atacante gerado
achou as reentrâncias sem código do usuário. As propriedades mais fortes do ADR 0035 e do
ADR 0037 melhoraram a detecção nas quatro ferramentas.

A parte formal entregou o que a decisão D9 prometia: o interpretador que roda é o extraído das
provas, com desempenho folgado. A especificação, as provas, o corpus, os testes de execução e o
teste diferencial formam uma cadeia em que cada elo é conferido. O preço é o escopo, e o limite
de uso no dia a dia é o MiniSol, não o motor.

## 10. Trabalho futuro

- **Ampliar o núcleo.** A F13 completou o MiniSol no núcleo em incrementos: `string` (F13a,
  ADR 0031), tuplas (F13b, ADR 0032), declarações de nível de arquivo com nomes qualificados
  (F13c, ADR 0033) e tamanhos de array por constante com os itens pequenos (F13d, ADR 0034). O
  próximo passo de escopo é a herança (seção 8 do plano).
- **Um backend EVM**, por exemplo via hevm, para rodar contratos fora do MiniSol com o mesmo
  motor, com o interpretador formal como oráculo no subconjunto.
- **No motor:**
  - implantações dentro das sequências;
  - várias reentradas por passo;
  - geração guiada por cobertura, que deu vantagem ao Foundry em defeitos de vários passos. Um
    sinal de novidade calculado fora do interpretador não trouxe ganho (ADR 0039); a cobertura real
    de ramos exige instrumentar o interpretador no Rocq.
- **Propriedades funcionais nos estudos de caso** e uma nova rodada dos experimentos (ADR 0029).
- **Provas que faltam:** a conservação de ether e a independência da ordem de avaliação.
- **Abrir o repositório**, para a GitHub Action baixar o binário das releases.

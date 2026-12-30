# Boitatá — contexto para o Claude Code

Ferramenta de testes baseados em propriedades (estilo QuickCheck) para contratos Solidity,
baseada na monografia de L. F. L. A. Vieira (UFOP, 2018) e atualizada para o ecossistema atual.
**Leia `docs/PLANO.md` antes de qualquer tarefa**: ele tem as decisões (D1–D14), a arquitetura,
a formalização em Coq, o escopo do MiniSol e as fases F0–F12.
A especificação do MiniSol (gramática, sintaxe abstrata, tipos, regras de tipagem, restrições
`R-*`/`OUT-*` e, na Parte II, a semântica operacional) está em `docs/semantica/minisol.tex`; o
corpus `tests/minisol/` é a referência de aceitação e rejeição, e `tests/semantica/` a dos fatos
de execução.

A ferramenta se chama Boitatá (comando `boitata`, sem acento) desde a versão 0.3.0; antes, `solpbt`
(ADR 0042). Tudo o que o usuário da CLI vê usa o nome novo. Os pacotes `solpbt-*`, os módulos
`SolPbt.*`, as variáveis `SOLPBT_*`, o harness dos experimentos e os ADRs antigos ficam com o antigo.

## Regras do projeto

- Siga a ordem das fases. O marco M1 e o seu checkpoint de desempenho estão concluídos
  (ADR 0003: arquitetura A, interpretador extraído). O benchmark `cabal bench solpbt-core-bench`
  falha abaixo de 5 000 tx/s: se uma mudança derrubar o desempenho, investigue antes de continuar.
- Escopo: só o MiniSol. Backend EVM, herança e demais itens da seção 8 do plano são trabalho
  futuro; não os implemente sem uma decisão nova registrada.
- Alvo: Solidity 0.8.x mais recente. A semântica segue a documentação oficial do Solidity, não
  as definições da monografia (a seção 2.3.2 dela tem erros de visibilidade).
- Coq/Rocq é a fonte da verdade: sintaxe, tipos, type checker, semântica relacional e
  interpretador ficam em `coq/` e são extraídos para `hs/solpbt-core/`. Nunca edite à mão o
  código extraído; altere o `.v` e regenere.
- Na parte executável do Coq, use apenas definições simplesmente tipadas (sem tipos dependentes
  que gerem `unsafeCoerce` na extração).
- Mapas finitos no Coq só pelas operações de `coq/Maps.v` (`empty`, `get`, `set`, `restrict`),
  que a extração realiza com `Data.Map`. Nunca dependa da representação em lista (ADR 0006).
- A formalização cobre o fragmento do marco M1 e os incrementos já feitos da F3b (tipos valor:
  ADR 0009; elaboração da forma concreta em `coq/Elab.v`: ADR 0010; arrays, structs e enums em
  storage: ADR 0011; memória: ADR 0012; valores profundos na fronteira da ABI: ADR 0013;
  eventos e erros customizados: ADR 0014; constantes e imutáveis: ADR 0015; modificadores:
  ADR 0016; ether e `payable`: ADR 0017; chamadas externas de alto nível: ADR 0018;
  `receive`, `fallback`, chamada de baixo nível e `try`: ADR 0019; literais de endereço e
  literal à esquerda de `bytesM`: ADR 0021; `e.length`, `e.balance`, `e.push`, `e.pop`
  resolvidos pelo tipo: ADR 0022; avaliação na compilação das partes de uma divisão,
  R-CONST-EVAL: ADR 0024; `keccak256` sobre a codificação ABI de tipos valor, com o
  Keccak-256 em `coq/Keccak.v`: ADR 0026; atribuição composta com o lado direito antes do
  lugar, `SOpAssign`: ADR 0027; `string`, tipo valor imutável na forma anotada, com
  R-STRING-STORAGE: ADR 0031, F13a; tuplas, com `SCall`/`SExt` ligando os retornos a locais
  novas e a desestruturação escrita pela elaboração com locais ocultas, e R-TUPLE-REF:
  ADR 0032, F13b; declarações de nível de arquivo e nomes qualificados, com nomes canônicos
  `C.S` dados pela elaboração (`scope_c`): ADR 0033, F13c; tamanho de array por expressão
  constante, `b.length` de `bytesM` e o resultado da chamada de baixo nível numa variável de
  estado: ADR 0034, F13d). Com a F13, todo o MiniSol da especificação está no núcleo. Uma
  extensão nova estende também `Surface.v` e `Elab.v`, mantém os teoremas sem `Admitted` e
  ganha um exemplo confirmado no EVM.
- Programas Haskell novos são escritos na EDSL tipada (`SolPbt.EDSL`, ADR 0020), que gera a
  forma concreta elaborada pelo código extraído; um programa da EDSL que compila passa no type
  checker. `SolPbt.Core.Build` (forma concreta sem verificação) fica para os testes do núcleo, e
  a forma anotada à mão (`SolPbt.Core.Build.Annotated`) só nos testes. A exceção é o atacante
  gerado (`SolPbt.PBT.Attacker`, ADR 0023), escrito na forma concreta a partir de assinaturas
  conhecidas só em tempo de execução: ele é conferido pela elaboração quando o mundo é criado,
  e uma propriedade nos testes confere que o atacante de programas aleatórios é aceito.
- Na EDSL, só a API de `SolPbt.EDSL`: não exporte construtores nem crie handles por fora dos
  combinadores. Toda restrição nova da elaboração ou do type checker vira uma restrição de tipo
  na EDSL (ou um erro residual da montagem, documentado no ADR 0020), com um caso em
  `hs/solpbt-edsl/ill-typed/`.
- Teoremas obrigatórios (seção 3 do plano) não podem ter `Admitted` na branch principal. Em
  branches de trabalho é permitido. Teste conjecturas com QuickChick antes de prová-las.
- Inteiros Solidity são de 256 bits: nunca use `Int` do Haskell para valores Solidity.
- Fora de `solpbt-core`, execute contratos só pela API `SolPbt.Core.World` (ADR 0007), que
  garante as hipóteses dos teoremas: programa aceito pelo type checker e estado alterado só
  por transações. Resultados esperados nos testes Haskell dos exemplos são confirmados no EVM
  em `tests/semantica/test/ExamplesM1.t.sol`, `ExamplesF3b.t.sol`, `ExamplesF11.t.sol` e
  `ExamplesF13.t.sol`. No núcleo, uma string é a sequência de bytes (um `Char` de 0 a 255 por
  byte); converta texto com `SolPbt.Core.Utf8`.
- Todo Solidity gerado pelo pretty-printer deve compilar com `solc` (checado no CI). O
  pretty-printer (`SolPbt.Syntax.Pretty`, ADR 0021) imprime a forma concreta; os golden tests
  ficam em `hs/solpbt-syntax/test/golden` (`SOLPBT_ACCEPT=1 cabal test solpbt-syntax` os
  reescreve), e `scripts/check-pretty.py` compila os golden e contratos aleatórios da EDSL
  impressos (`cabal run pretty-gen`) e roda os testes dos exemplos no EVM contra os exemplos
  impressos.
- O parser (`SolPbt.Syntax`, ADR 0022) lê `.sol` como a forma concreta (`parseProgram`) e a
  elabora (`loadProgram`); `cabal run parse-check -- ARQUIVO...` confere arquivos. Ele precisa
  satisfazer `parseProgram (renderProgram p) == Right (canonical p)`: uma forma nova no
  pretty-printer ou em `Surface.v` exige o caso correspondente no parser, no gerador de
  `hs/solpbt-syntax/test/RoundTrip.hs` e, se o printer a escreve ambígua, em `canonical`.
  Reescritas de comandos no parser (como `for` e `do`-`while` → `while`) precisam de
  confirmação no EVM contra a leitura impressa (`tests/semantica/test/Loops.t.sol`). Quando um
  recurso pendente ganhar forma em `Surface.v`, tire o caso de `pendingCases`
  (`hs/solpbt-syntax/test/Corpus.hs`).
- O motor PBT (`SolPbt.PBT`, ADR 0008 e ADR 0023) executa campanhas preparadas por um roteiro
  (`SetupM`, `fromSetup`), que a exportação para o Foundry (`SolPbt.PBT.Foundry`) refaz. Os
  contraexemplos exportados em `tests/pbt/export` são golden (`SOLPBT_ACCEPT=1 cabal test
  solpbt-pbt` os reescreve) e `scripts/check-pbt-export.py` confere no EVM, nos dois geradores,
  que cada um falha na conferência final com cada passo igual ao interpretador. Uma mudança nos
  geradores, no shrinking ou na exportação exige regenerar os golden e rodar o script.
- O teste diferencial (`hs/solpbt-difftest`, ADR 0024) exporta sequências aleatórias sobre
  contratos gerados pela EDSL e sobre os exemplos (`exportReplay`) e `scripts/check-difftest.py`
  as roda no EVM, nos dois geradores. Uma divergência é um bug na semântica, na extração, no
  pretty-printer ou na exportação: investigue e corrija na fonte (no Rocq, se for a semântica),
  ou, se for uma diferença deliberada, registre-a na especificação ("O que o modelo não cobre")
  e no ADR. Rode o script depois de mudar a semântica, o gerador da EDSL ou a exportação.
- A CLI (`hs/solpbt-cli`, ADR 0025) monta as campanhas pela convenção de implantação
  (`SolPbt.PBT.Deploy`: contratos de teste como raízes, dependências pelo construtor, uma campanha
  por implementação de interface, argumentos de construtor gerados novos a cada sequência:
  ADR 0040), com tags NatSpec `@custom:boitata-*` e `boitata.toml`. A saída
  de `boitata test examples tests/pbt --seed 1` é golden (`tests/cli/expected.txt`;
  `SOLPBT_ACCEPT=1 cabal test solpbt-cli` o reescreve): uma mudança no motor, nos geradores ou na
  convenção exige revisar o golden. A GitHub Action (`action.yml`) baixa o binário da release
  (`release.yml`, numa tag `v*`) e confere o sha256 publicado nela; `action-download.yml` confere
  esse caminho depois de cada release. O job `cli` do CI usa a Action com o binário do job
  `haskell` e confere os contraexemplos exportados com `scripts/check-pbt-export.py --root tests/cli`.
- Os estudos de caso (`case-studies/`, ADR 0028) são arquivos `.sol` que a CLI roda no
  diretório, com o orçamento de `case-studies/boitata.toml`: em cada arquivo, uma interface, a
  versão correta, variantes com um defeito cada (marcado `// BUG:`) e um contrato de teste. A
  saída com `--seed 10` é golden (`case-studies/expected.txt`; `SOLPBT_ACCEPT=1 cabal test
  solpbt-cli` o reescreve): as versões corretas passam e cada variante falha. O job `cli` do CI
  exporta os contraexemplos e os confere com `scripts/check-pbt-export.py --root case-studies`.
  Os exemplos têm contratos de teste com invariantes que valem para qualquer semente (o CI os
  roda com a semente da execução); os exemplos com bugs plantados ficam sem.
- Os experimentos da F11c (`hs/solpbt-experiments`, `experiments/`, ADR 0029) comparam o Boitatá
  com Echidna, Medusa e Foundry: `solpbt-exp` gera, por campanha ou mutante, o programa impresso e
  um harness em Solidity (fora do MiniSol) com as mesmas implantações, funções e propriedades da
  campanha do Boitatá; `experiments/run.py` roda as ferramentas (instaladas por
  `scripts/setup-toolchain.sh experiments`) e escreve `experiments/RESULTADOS.md` a partir de
  `experiments/results/*.csv`. Não rodam no CI. Uma mudança no motor, nos geradores, na convenção
  ou no harness invalida os resultados: rode os experimentos de novo antes de citá-los.
- O tutorial (`docs/tutorial/`, ADR 0030) é testado pelo pacote `hs/solpbt-tutorial`: o exemplo
  Haskell (`Tutorial.Savings`), a saída da CLI em `docs/tutorial/solidity` com `--seed 1` (golden
  `expected.txt`; `SOLPBT_ACCEPT=1 cabal test solpbt-tutorial` o reescreve) e os blocos cercados
  `solidity`, `toml`, `text` e `haskell` dos textos, que precisam ser cópias dos arquivos (uma
  linha só com `...` separa partes). Uma mudança no motor, nos geradores, na convenção ou na saída
  da CLI exige revisar o golden e os trechos. O job `cli` do CI exporta os contraexemplos do
  exemplo e os confere no EVM. O relatório (`docs/RELATORIO.md`) cita números medidos: atualize-os
  ao mudar o que eles medem.
- Testes: `make -C coq` (Coq + extração; rode antes do Haskell), `make -C coq qc` (QuickChick),
  `cabal test all` (Haskell, na raiz), `scripts/check-edsl-ill-typed.py` (programas mal tipados
  da EDSL não compilam), golden tests em `hs/solpbt-syntax/test/golden` e
  `scripts/check-pretty.py` (Solidity impresso no solc e no EVM),
  `scripts/check-pbt-export.py` (contraexemplos exportados no EVM),
  `scripts/check-difftest.py` (teste diferencial: interpretador × solc + EVM).
- Corpus: `scripts/check-corpus.py` confere `tests/minisol/`, `examples/`, `case-studies/` e o
  exemplo do tutorial contra o solc 0.8.39 (legado e via-IR). Todo fato sobre o solc usado na especificação deve ter um caso no corpus.
- Semântica: `tests/semantica/run-both.sh` confirma no EVM (legado e via-IR) cada fato de execução
  usado pela semântica; a especificação cita os testes pelo nome, e o check-corpus verifica as citações.
- Decisões novas de arquitetura viram um ADR curto em `docs/decisoes/` e atualizam `docs/PLANO.md`.
- Código, identificadores e as mensagens da CLI, da exportação e da Action em inglês (ADR 0042);
  documentação em português, e também os erros de compilação da EDSL. A exceção é o `README.md`, em
  inglês, com a versão em português em `README.pt-BR.md`: uma mudança num vale para o outro.

# ADR 0030 — F12: documentação, tutorial testado e relatório de resultados

- **Status:** aceita (F12, 2026-12-01)
- **Refina:** a F12 do plano (README, tutorial da EDSL e de `invariant_*`, semântica, relatório
  de resultados)

## Contexto

A F12 fecha o projeto com a documentação. Até a F11, o README acumulava o histórico das fases, a
especificação tinha trechos no futuro ("será formalizada", "por enquanto no fragmento M1"), e
não havia um texto para quem quer usar a ferramenta. O risco de um tutorial é envelhecer: o
código muda, a saída da CLI muda, e o texto continua mostrando o que já não é verdade.

## Decisão

1. **Organização.**
   - `docs/tutorial/` tem o índice e duas partes. `01-solidity.md` cobre as propriedades em
     Solidity e a CLI, sem Haskell. `02-haskell.md` cobre a EDSL e a API Haskell.
   - `docs/RELATORIO.md` é o relatório de resultados.
   - O `README.md` fica voltado para quem usa: o que é, um exemplo, links, status, build e
     testes. O histórico fase a fase sai do README; ele está no plano, nos ADRs e no relatório.
   - A especificação continua em LaTeX.

2. **Um exemplo só.** O tutorial usa um cofre de poupança (`docs/tutorial/solidity/Savings.sol`):
   depósitos travados por um prazo e uma taxa no saque. A versão correta e duas variantes com
   defeito implementam a mesma interface, uma com reentrância e outra com a taxa em
   `unchecked`. O exemplo foi escolhido para passar, num arquivo, por:
   - uma campanha por implementação de interface;
   - o atacante gerado, com um `warp` no contraexemplo;
   - uma `invariant_*` com retorno e uma sem retorno;
   - uma `property_*` com pré-condição;
   - a tag `@custom:solpbt-args` e o `solpbt.toml`;
   - a exportação para o Foundry.

   A parte Haskell escreve o mesmo cofre na EDSL, com as variantes vindas de um parâmetro, e
   mostra o que a CLI não faz: um invariante sobre todas as chaves de um `mapping`, a forma
   Solidity dele no teste exportado e uma propriedade QuickCheck sobre a API de execução.

3. **O tutorial é testado.** O pacote `hs/solpbt-tutorial` tem o código Haskell do tutorial
   (`Tutorial.Savings`) e um teste que confere:
   - **o exemplo Haskell:** as variantes passam no type checker; a campanha da versão correta
     passa, e o atacante quebra o invariante na reentrância; a taxa em `unchecked` escapa da
     campanha e é pega pela propriedade QuickCheck; o contraexemplo exportado traz a forma
     Solidity do invariante;
   - **a saída da CLI** no diretório do exemplo, com `--seed 1`, como golden
     (`docs/tutorial/solidity/expected.txt`; `SOLPBT_ACCEPT=1` o reescreve);
   - **os trechos dos textos.**
     - Em `01-solidity.md`, cada bloco cercado `solidity`, `toml` e `text` é uma cópia de
       `Savings.sol`, `solpbt.toml` e `expected.txt`.
     - Em `02-haskell.md`, cada bloco `haskell`, `solidity` e `text` é uma cópia de
       `Tutorial/Savings.hs`, do programa impresso e dos relatórios das campanhas.
     - Uma linha só com `...`, `// ...` ou `-- ...` separa partes, que precisam aparecer no
       arquivo nessa ordem.
     - Blocos de outras linguagens (`sh`, `console`, `yaml`) não são conferidos.

   Além disso, `scripts/check-corpus.py` compila o `Savings.sol` nos dois geradores. O job `cli`
   do CI roda a Action no diretório do exemplo, confere que a versão correta passa e as duas
   variantes falham, e confere no EVM os dois contraexemplos exportados
   (`check-pbt-export.py --root docs/tutorial/solidity`).

4. **Orçamento do exemplo.** O `solpbt.toml` do tutorial pede 2000 sequências. Com o padrão de
   500, a reentrância escapou em 4 de 30 sementes. Com 2000, ela foi achada nas sementes 1 a 100,
   e a versão correta passou em todas.

5. **Especificação.** A revisão não muda a semântica:
   - o título e as partes perdem a fase de origem;
   - os trechos no futuro passam ao presente;
   - os teoremas dizem o que está provado. A completude está provada. A aritmética checked e o
     fuel são testados com QuickChick. A conservação de ether e a independência de ordem não
     estão provadas;
   - as pendências viram "Pendências resolvidas e limitações conhecidas".

6. **Relatório.** Os números foram medidos na versão desta fase:
   - o benchmark dá cerca de 159 mil tx/s;
   - os testes Haskell somam 742, e o tamanho do Rocq e do Haskell foi contado nos arquivos;
   - os números dos experimentos vêm da F11c, sem nova rodada. O motor, os geradores, a convenção
     e o harness não mudaram desde então (CLAUDE.md).

## Verificação

- `cabal test solpbt-tutorial` (12 testes). Como controle, uma linha alterada num trecho de
  `01-solidity.md` faz o teste falhar com "o trecho solidity não é uma cópia do arquivo".
- O exemplo Solidity rodou com as sementes 1 a 100. Os contraexemplos exportados falham no
  `forge test` (`check-pbt-export.py --root docs/tutorial/solidity`, nos dois geradores). O teste
  exportado pela campanha Haskell foi conferido à mão num projeto Foundry de rascunho. Ele falha
  com `solpbt: invariante quebrado: o cofre cobre todos os saldos`.
- `scripts/check-corpus.py`, `cabal test all` e `make -C docs/semantica`, sem referências
  indefinidas.

## Consequências

- Uma mudança no motor, nos geradores, no shrinking, na convenção ou na saída da CLI que altera
  o exemplo exige rodar `SOLPBT_ACCEPT=1 cabal test solpbt-tutorial` e atualizar os trechos que
  mudaram. Enquanto isso não for feito, o teste falha, e o texto não fica para trás em silêncio.
- As afirmações em prosa (por exemplo, "achada nas 100 primeiras sementes") não são conferidas
  automaticamente. As que dependem de medição estão neste ADR com o método.
- O tutorial e o README apontam a GitHub Action com `v0.1.0`, que ainda não existe; os dois
  dizem isso.

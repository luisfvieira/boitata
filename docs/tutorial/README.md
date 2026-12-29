# Tutorial do Boitatá

O `boitata` testa contratos Solidity com propriedades, no estilo do QuickCheck. Ele gera
sequências de transações com vários atores, envios de ether, mudanças do relógio e um contrato
atacante. Executa as sequências num interpretador com semântica formal, confere as
propriedades depois de cada passo e reduz uma falha a um contraexemplo mínimo. O contraexemplo
pode ser exportado como teste Foundry.

O tutorial usa um exemplo só, um cofre de poupança com depósitos travados por um prazo e uma
taxa no saque, e duas variantes com defeito: uma reentrância e um overflow em `unchecked`.

1. [Propriedades em Solidity](01-solidity.md): o contrato de teste, `invariant_*` e
   `property_*`, a configuração, a leitura do contraexemplo, a exportação para o Foundry e o
   CI. Não precisa de Haskell.
2. [A EDSL e a API Haskell](02-haskell.md): o mesmo cofre escrito na EDSL tipada, uma campanha
   com invariante Haskell e atacante gerado, a exportação e uma propriedade QuickCheck sobre a
   API de execução.

O exemplo é testado no CI. A saída da linha de comando é um golden
([`solidity/expected.txt`](solidity/expected.txt)). Os contraexemplos exportados falham no EVM.
Um teste confere que os trechos de código dos textos são cópias dos arquivos
([`hs/solpbt-tutorial`](../../hs/solpbt-tutorial/)). Depois de mudar o exemplo, o motor ou a
saída da linha de comando, rode `SOLPBT_ACCEPT=1 cabal test solpbt-tutorial` e atualize os
trechos que mudaram.

Para ir além do tutorial:
- a [especificação do MiniSol](../semantica/minisol.tex): sintaxe, tipos, restrições e semântica
  operacional (`make -C docs/semantica` gera o PDF);
- o [relatório de resultados](../RELATORIO.md): o que o projeto construiu e mediu;
- o [plano](../PLANO.md) e as [decisões](../decisoes/).

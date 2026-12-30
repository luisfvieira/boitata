# ADR 0042 — A ferramenta passa a se chamar Boitatá

- **Status:** aceita (2026-12-29)
- **Refina:** ADR 0025 (CLI e GitHub Action), ADR 0023 (atacante gerado e exportação)

## Contexto

`solpbt` descrevia a ferramenta, mas não era um nome para apresentá-la ao público. O projeto vai
ganhar uma cópia pública (ADR 0038), e trocar o nome depois quebraria os `uses:` da Action e os
links. As ferramentas da área têm nomes de criaturas, como Echidna e Medusa.

## Decisão

1. **Nome.** Boitatá, a cobra de fogo do folclore brasileiro que protege os campos. Sem acento,
   `boitata`, no comando, nos arquivos e nos identificadores. A cópia pública é
   `luisfvieira/boitata`.
2. **O que muda.** Tudo o que o usuário da CLI vê: o executável, `boitata.toml`, as tags
   `@custom:boitata-*`, o `BoitataAttacker`, os nomes e as mensagens (`boitata: ...`) dos testes
   Foundry exportados, a GitHub Action, o pacote da release e a documentação.
3. **O que fica.** Os pacotes `solpbt-*`, os módulos `SolPbt.*`, `coq/ExtrSolPbt.v`, as variáveis
   `SOLPBT_*`, o switch do opam, o rótulo do runner, `solpbt-exp` e os nomes do harness dos
   experimentos. Os ADRs anteriores e os resultados gravados também ficam: neles, `solpbt` é o
   Boitatá.
4. **Sem compatibilidade.** O `solpbt.toml` e as tags `@custom:solpbt-*` deixam de ser lidos. As
   releases anteriores saíram só no repositório privado, então a troca não afeta outros usuários.
   Ela sai na versão 0.3.0.
5. **Licença dos testes.** Os testes em Solidity escritos à mão passam de `UNLICENSED` para
   `Apache-2.0`, a licença do projeto. O pretty-printer e a exportação continuam escrevendo
   `UNLICENSED`, porque imprimem contratos do usuário, cuja licença a ferramenta não decide. Os
   arquivos gerados guardados no repositório têm esse cabeçalho, e o `NOTICE` diz que a licença do
   projeto vale para eles.

6. **Saída em inglês.** Tudo o que a CLI, os testes Foundry exportados e a GitHub Action escrevem
   passa do português para o inglês, como os erros do parser já eram: quem usa Solidity não precisa
   ler português, e mudar a saída depois da primeira release pública afetaria quem a processa. Os
   atores aparecem como `actor1`, a forma que a configuração já aceitava. Os nomes dos invariantes
   Haskell e as mensagens de `require` dos exemplos também ficam em inglês, porque aparecem no
   relatório e nos testes exportados. A documentação, os comentários e os erros de compilação da
   EDSL em Haskell continuam em português.

## Consequências

- As campanhas não mudam: com a mesma semente, os golden diferem só no nome, na versão e no idioma. Os
  resultados dos experimentos continuam válidos, e o `experiments/run.py` lê `solpbt` nos CSV como
  `boitata`.
- `experiments/work`, que não é versionado, precisa ser gerado de novo (`experiments/run.py prepare`).

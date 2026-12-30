# Changelog

O que foi implementado em cada versão do Boitatá (antes, `solpbt`), da mais nova para a mais antiga.
As decisões estão nos [ADRs](docs/decisoes/), e os números entre parênteses são os PRs.

## 0.3.0 — 2026-12-29

A ferramenta passa a se chamar **Boitatá** (ADR 0042). As campanhas não mudam: a mesma semente dá o
mesmo resultado que na 0.2.1.

### Mudanças que podem afetar o seu projeto

Os nomes antigos deixam de ser lidos. Para atualizar um projeto:

| Antes | Agora |
|---|---|
| `solpbt test`, `solpbt check` | `boitata test`, `boitata check` |
| `solpbt.toml` | `boitata.toml` |
| `@custom:solpbt-args`, `-value`, `-skip` | `@custom:boitata-args`, `-value`, `-skip` |
| `uses: luisfvieira/solidity-pbt@v0.2.1` | `uses: luisfvieira/boitata@v0.3.0` |
| `solpbt-linux-x86_64.tar.gz` | `boitata-linux-x86_64.tar.gz` |

A saída da linha de comando, os testes exportados e a GitHub Action agora são em inglês: `FALHOU` virou
`FAILED`, e os atores, `actor1`, `actor2` etc. Um script que lê a saída precisa ser ajustado.

Um valor mal formado numa tag ou no `boitata.toml` agora mostra a explicação do erro. Antes, a mensagem
trazia só um `^`.

Nos testes Foundry exportados, o atacante agora é o `BoitataAttacker`, e as mensagens começam com
`boitata:`. A Action exporta para `boitata-counterexamples`, se `export-dir` não disser outro.

### Projeto

- O código fica público em [`luisfvieira/boitata`](https://github.com/luisfvieira/boitata), com o
  histórico completo e as releases a partir desta (ADR 0041).
- Os testes em Solidity escritos à mão passam para a licença Apache-2.0, a do projeto.
- O runner auto-hospedado se limpa antes de cada job (ADR 0038, #43).

## 0.2.1 — 2026-12-29

O MiniSol aceito é o mesmo da 0.2.0. Esta versão acha mais defeitos e corrige a CLI em sistemas sem
UTF-8.

### Mudanças que podem afetar o seu projeto

- **Argumentos de construtor** sem configuração agora mudam a cada sequência; antes, havia um sorteio
  por campanha. Uma propriedade precisa valer para quaisquer argumentos que o construtor aceite: se
  ela supõe uma faixa, exija-a no construtor ou fixe o valor na configuração. `vary-args = false`, em
  `[test]`, volta ao comportamento anterior (ADR 0040, #38).
- **Códigos de saída.** O código 1 agora significa só "uma propriedade falhou". Opções inválidas e
  exceções inesperadas saem com 2; antes, saíam com 1 (#41).
- **A mesma semente pode dar outra campanha** que na 0.2.0, porque o gerador mudou.

### Melhorias

- O gerador de inteiros também sorteia a ordem de grandeza, e acha defeitos que só aparecem com
  valores muito grandes (ADR 0037, #37).
- Os invariantes são conferidos também logo depois da implantação de cada sequência (ADR 0040, #38).
- O contraexemplo reduz também os argumentos de construtor gerados, e o teste Foundry exportado os
  usa (ADR 0040, #38).
- Estudos de caso: um cofre ERC-4626 (ADR 0036, #35) e propriedades mais fortes no Bank e no
  BlackJack (ADR 0035, ADR 0037, #35, #36, #37).

### Correções

- A CLI lê e escreve em UTF-8 em qualquer locale. Com `LC_ALL=C`, ela quebrava na primeira linha
  (#41).
- A GitHub Action confere o sha256 publicado na release antes de extrair o binário (#33).

### Projeto

- Licença Apache-2.0; os exemplos em Solidity ficam com MIT (#33).
- README em inglês, com a versão em português em `README.pt-BR.md` (#33).
- O binário, para Linux x86_64, é compilado num contêiner Ubuntu 22.04 e usa a libgmp do sistema
  (ADR 0041, #40).
- O CI pode rodar em runners auto-hospedados (ADR 0038, #39).

## 0.2.0 — 2026-12-03

Todo o MiniSol da especificação passa a rodar no interpretador (F13).

- `string`: variáveis, parâmetros, retornos, chaves de mapeamento e mensagens de `require` e `revert`
  que não são literais (ADR 0031, #27).
- Tuplas: funções com vários retornos, declaração e atribuição por desestruturação (ADR 0032, #28).
- Structs, enums, eventos e erros no nível do arquivo, e nomes qualificados como `C.S` (ADR 0033,
  #29).
- Tamanho de array por expressão constante, `b.length` de `bytesM` e o resultado de uma chamada de
  baixo nível guardado numa variável de estado (ADR 0034, #30).

## 0.1.0 — 2026-12-01

Primeira versão, com as fases F0 a F12 do [plano](docs/PLANO.md).

- **MiniSol**, um subconjunto do Solidity 0.8.x, com especificação própria de sintaxe, tipos e
  semântica: tipos valor, `mapping`, arrays, structs, enums, memória, eventos, erros customizados,
  constantes e imutáveis, modificadores, ether, chamadas externas, `try`/`catch` e `keccak256` (#2,
  #3, #7 a #17, #23).
- **Formalização em Rocq**, com o interpretador extraído para Haskell. Estão provados, entre outros,
  a correção e a completude do interpretador, a segurança de tipos e a atomicidade do revert (#4,
  #5, #8).
- **Motor de testes**: sequências de transações com vários atores, ether, avanços do relógio e um
  contrato atacante que procura reentrâncias; contraexemplos mínimos, exportados como testes Foundry
  (ADR 0023, #6, #20).
- **Linha de comando** `solpbt test` e `solpbt check`, com propriedades `invariant_*` e `property_*`
  em Solidity, `solpbt.toml`, tags NatSpec e uma GitHub Action (ADR 0025, #22).
- **EDSL tipada em Haskell**, pretty-printer e parser de Solidity (ADR 0020 a ADR 0022, #17 a #19).
- **Teste diferencial** contínuo do interpretador contra o `solc` e o EVM (ADR 0024, #21).
- **Estudos de caso** (BlackJack, ERC-20 e banco) e comparação com Echidna, Medusa e Foundry
  (ADR 0028, ADR 0029, #24, #25).
- **Tutorial** testado no CI e relatório de resultados (ADR 0030, #26).

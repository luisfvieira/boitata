# ADR 0037 — Ordem de grandeza no gerador de inteiros e checks-effects-interactions no BlackJack

- **Status:** aceita (2026-12-10)
- **Refina:** ADR 0023 (motor PBT: geradores e shrinking), ADR 0035 (propriedades dos estudos)
- **Atualiza:** ADR 0029 (os números da comparação vêm de uma rodada nova)

## Contexto

A rodada de 2026-12-07 (ADR 0029, ADR 0035) deixou dois pontos fracos do solpbt com causa
conhecida:

- **Valores médios.** O gerador de `uintN` e `intN` sorteava bordas, inteiros pequenos (até 100),
  vizinhos do dicionário ou um valor uniforme no intervalo todo. Num `uint256`, o uniforme quase
  sempre dá um valor da ordem de 2²⁵⁵, e nada sorteava as ordens de grandeza do meio. O mutante
  `ERC4626/m0131` (`burnShares` com `totalSupply *= shares`) só quebra `invariant_backed` quando o
  produto em `mulDiv` passa de 2²⁵⁶, o que pede três fatores perto de 2⁸⁵: o Foundry o matou
  depositando cerca de 2,9·10³⁵, e o solpbt não o matou em nenhuma de 20 sementes. O gerador do
  Foundry sorteia primeiro o número de bits e depois o valor.
- **`BlackJackReentrant`.** Era achado em 86 a 89 de 100 sementes, só por `invariant_solvent`,
  e o ADR 0035 o apontou como o próximo candidato a uma propriedade mais direta.

## Decisão

1. **Ordem de grandeza.** Nos tipos cujo maior valor passa de 2²¹, o peso 2 que o sorteio uniforme
   tinha se divide em dois casos de peso 1: o uniforme e um sorteio de ordem de grandeza
   (`genMagnitude`). Ele sorteia o número de bits, uniforme de 22 até o do tipo, e um valor com
   esse número de bits; com peso menor, uma potência de 10 vezes 1 a 9 (as quantias de tokens são
   múltiplos de 10¹⁸). Bordas, pequenos e dicionário não mudam de peso, e os tipos estreitos
   (`uint8`, `uint16`, `int16`) ficam como antes. Em `intN`, o sinal é sorteado.

   O sorteio começa acima de 2²⁰ de propósito. O interpretador tem fuel de 10⁶ por transação
   (`World`) e cobra de uma alocação o seu tamanho (`afford` em `coq/Interp.v`): um array de mais de
   10⁶ elementos esgota o fuel na hora, como no EVM esgotaria o gás. Entre 101 e 2²⁰, o array cabe
   no fuel, e o interpretador o percorre como lista, em tempo quadrático. Numa primeira versão sem
   o piso, o `tagSum(n)` do exemplo `Ledger` (`new uint8[](n)` e dois laços até `n`) fez o teste
   do exemplo rodar 271 s numa execução e mais de 40 minutos noutra, contra cerca de 0,1 s. Os
   valores dessa faixa continuam a vir do dicionário e dos tipos estreitos, como antes.

2. **Shrinking.** Um remetente de dois ou mais passos pode ser trocado por um ator anterior em
   todos eles de uma vez, antes das trocas passo a passo. O teste do Catalog com o evento antigo
   achou um mínimo local: `register` e `update` de `bob`, em que trocar só um dos remetentes por
   `alice` faz o `update` reverter com `NotOwner`. A troca conjunta dá `alice` nos dois. O custo
   da sequência continua caindo a cada candidato aceito, então a redução termina.

3. **BlackJack.** O `Gambler` guarda, no `receive`, o crédito que a mesa mostra quando paga, e
   `cashOut` confere com `assert` que esse crédito era zero (a mesa zera o crédito antes de pagar:
   checks-effects-interactions, visto por quem recebe) e que o saldo da mesa caiu exatamente o
   crédito sacado. O `assert` não fica no `receive`: a mesa transforma uma falha do pagamento em
   `TransferFailed`, e o `Panic` se perderia. O `BlackJackReentrant` quebra a primeira conferência
   em qualquer saque do `Gambler`, com ou sem reentrada e qualquer que seja o saldo da mesa.

   A propriedade é mais forte que a solvência: uma implementação que pagasse antes de zerar o
   crédito, protegida por uma trava contra reentrada, seria segura e falharia nela. A escolha é
   deliberada: checks-effects-interactions é o padrão da documentação do Solidity, e as cinco
   implementações do estudo o seguem, menos a variante com o defeito. O harness das outras
   ferramentas registra o `Panic(0x01)` de qualquer alvo (ADR 0029), então a propriedade vale nas
   quatro.

4. **Experimentos.** Os experimentos da F11c rodam de novo uma vez, com o gerador e o BlackJack
   novos, e os números de `experiments/RESULTADOS.md`, do ADR 0029, do relatório, do plano e dos
   READMEs passam a ser os dessa rodada.

## Verificação

A configuração de detecção é a dos experimentos (`candidates = 1`, `shrink-budget = 0`, 10 000
sequências de até 30 passos); "mediana" é a das chamadas até a falha.

### Gerador

| Campanha | Antes | Depois | Peso 2 para a ordem de grandeza |
|---|---|---|---|
| `ERC4626/m0131` (sementes 1 a 20) | 0/20 | 16/20; mediana 33 396 | 19/20; mediana 10 856 |
| `TokenInfiniteAllowance` (sementes 1 a 50) | 48/50; mediana 38 828 | 48/50; mediana 38 828 | 45/50; mediana 38 371 |

- A última coluna é a alternativa medida e descartada: dar à ordem de grandeza o peso 2 do
  uniforme, e ao uniforme peso 1, mata o m0131 mais cedo, mas tira peso dos valores pequenos e do
  dicionário, e o `TokenInfiniteAllowance`, que pede uma quantia dentro do saldo, perdeu três
  sementes. Com a divisão adotada, ele não muda em nenhuma das 50.
- Nas versões corretas dos quatro estudos, nenhuma falha nas sementes 1 a 40 com a alternativa de
  peso 2, que sorteia mais valores grandes, nem nas sementes 1 a 10 da rodada dos experimentos
  (gerador adotado); nos exemplos, `solpbt test examples` passa com as sementes 2 a 8 nos dois
  pesos.
- Testes novos em `hs/solpbt-pbt/test`: em 2 000 sorteios de `uint256`, pelo menos 100 valores
  entre 2⁶⁰ e 2²⁰⁰ e nenhum entre 101 e 2²⁰; a troca conjunta de remetentes.

### BlackJack

`BlackJackReentrant`, sementes 1 a 100:

| Versão | Achado | Mediana |
|---|---|---|
| `invariant_solvent` (antes) | 89/100 | 40 682 |
| só o `assert` do saldo da mesa | 89/100 | 40 682 |
| as duas conferências (adotada) | 100/100 | 24 242 |

- As duas primeiras linhas usaram a primeira versão do gerador (peso 2 para a ordem de grandeza,
  sem o piso), e a última, o gerador adotado. Com o gerador antigo, o ADR 0035 mediu 86 de 100
  (sementes 11 a 110).
- A conferência do saldo sozinha não muda nada: as mesmas 11 sementes perdidas. O raro não é a
  solvência quebrar depois do roubo, e sim chegar ao roubo, que pede um crédito do `Gambler`, uma
  reentrada e uma mesa com pelo menos o dobro do crédito. A conferência do crédito no pagamento
  só pede um saque do `Gambler`.
- A versão correta não falha nas sementes 1 a 100 (primeira versão do gerador) nem nas sementes
  11 a 40 (peso 2 com o piso).
- O golden `case-studies/expected.txt`: com a semente 10, o contraexemplo do
  `BlackJackReentrant` tem 2 passos, um `round` e um `cashOut(false)` pelo atacante gerado, sem
  reentrada.

### Conferências

`cabal test all` (864 testes), `scripts/check-corpus.py`, `scripts/check-pbt-export.py` nas raízes
padrão, `tests/cli`, `case-studies` e `docs/tutorial/solidity` (11, 4, 14 e 2 contraexemplos no
EVM, legado e via-IR) e `scripts/check-difftest.py --seed 38` (510 casos, 0 divergências) passam.
O núcleo e o Rocq não mudaram.

### Experimentos

A rodada de 2026-12-10 (`experiments/RESULTADOS.md`, ADR 0029; 2 048 execuções, das 00h07 às
05h25, quatro de cada vez) comparada com a de 2026-12-07:

| | solpbt | Medusa | Foundry | Echidna |
|---|---|---|---|---|
| Campanhas das variantes que acharam o defeito (de 140) | 139 → 140 | 135 → 138 | 130 → 131 | 111 → 111 |
| `BlackJackReentrant` (de 10) | 9 → 10 | 10 → 10 | 5 → 8 | 10 → 10 |
| Mutantes mortos (de 332) | 101 → 102 | 104 → 104 | 100 → 101 | 85 → 85 |

- Nenhuma ferramenta acusou falha nas versões corretas. O `BlackJackReentrant` caiu de 40 182
  para 22 558 chamadas no solpbt (mediana) e é achado pelo `assert` do `Gambler` nas quatro
  ferramentas (no harness, `invariant_solpbtNoAssertFailure`); o contraexemplo do Medusa caiu de
  3 para 2 passos.
- O `ERC4626/m0131` morre no solpbt (27 863 chamadas), como no Foundry. Os mutantes que só o
  Medusa matou (4) e os que o solpbt perdeu (6) são raros nas outras sementes ou dependem da
  ordem dos endereços (ADR 0029).
- As outras mudanças são do acaso: só o BlackJack e o gerador do solpbt mudaram, e o Medusa não
  aceita semente. O Medusa passou a fazer de 116 025 a 128 593 chamadas nas campanhas sem falha
  (antes, até 127 346); o solpbt continua de 114 485 a 117 281.
- Os tempos das campanhas corretas ficaram na mesma faixa: 1,8–5,2 s no solpbt (antes,
  1,9–5,3 s).

## Consequências

- Os golden da CLI, dos estudos de caso e do tutorial mudaram; os exportados de `tests/pbt/export`
  não.
- O piso de 2²⁰ amarra o gerador ao fuel por transação: se o fuel padrão do `World` crescer, o
  piso precisa crescer junto.
- O custo quadrático dos arrays de memória no interpretador continua: um tamanho entre 10³ e 10⁶
  que venha do dicionário, ou de um `uint16`, ainda deixa uma transação lenta. Uma memória com
  mapas finitos no lugar das listas resolveria, com uma mudança no Rocq.

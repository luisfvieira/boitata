# ADR 0017 — F3b, incremento 7: ether e `payable`

- **Status:** aceita (F3b, incremento 7, 2026-11-26)
- **Refina:** ADR 0006 (ordem dos incrementos), ADR 0007 (API de execução)

## Contexto

Pela ordem do ADR 0006, depois dos modificadores vêm ether e `payable`. A especificação já
tinha os saldos no estado, o valor nas transações e no quadro (Φ.value), T-Amb, T-Bal,
T-Pay, CI-Pay, F-Fun (6) e as regras de validade e de implantação com valor. As chamadas
externas, `receive`/`fallback` e `call{value:}` ficam para o próximo incremento; neste, o
ether só entra num contrato por transações.

Antes de formalizar, os fatos foram conferidos. No EVM, nos dois geradores
(`tests/semantica/test/Ether.t.sol`): o valor é transferido antes de o código rodar
(`address(this).balance` já o inclui, também no construtor e nos inicializadores); uma
função que não é `payable` e o construtor que não é `payable` (inclusive o implícito)
rejeitam valor sem dados de revert; um revert devolve o valor; uma função interna lê o
`msg.value` do quadro; uma conta inexistente tem saldo 0. No solc 0.8.39: ler `msg.value` é
`view` (permitido em funções internas `view`); funções internas não são `payable`;
`msg.value` num argumento de modificador conta como uso pela função; `payable(e)` aceita
`address`, `address payable` e o literal 0, mas não `uint160`, `bytes20` nem outros
literais; `address payable` converte para `uint160` só passando por `address`; a chave de um
mapeamento não pode ser `address payable` (a gramática não aceita).

## Decisão

1. **Estado e transações.** A conta ganha `acc_balance`; o quadro, `fr_value`; as
   transações, o valor `v`. `transfer` debita o remetente e credita o destino antes do
   código (para si mesmo, nada muda); `set_balance` cria uma EOA se a conta não existe. Uma
   entrada que não é `payable` com `v > 0` reverte com `RNone` (`Tx_NotPayable`,
   `Tx_GetterValue`, `Tx_DeployNotPayable`). Na implantação, a conta nova fica com o saldo
   que o endereço já tinha mais `v` (`new_account`).

2. **Saldos em `uint256`.** A validade (`value_ok`) exige `v` em `uint256`, saldo do
   remetente suficiente e saldo do destino mais `v` em `uint256`. A última condição nunca
   falha numa rede real e evita modelar o total de ether. T3 passa a usar
   `wf_state = state_ok ∧ bal_ok` (todo saldo cabe em `uint256`), preservado por
   `transfer`, `set_balance` e `new_account`; é o que torna `e.balance` bem tipado.

3. **Sintaxe e tipagem.** `TAddrPay` (`address payable`), `EvValue` (`msg.value`, `uint256`,
   `view`), `EvThis` (`address(this)`, `address`, `view`), `EBalance` (`view`) e a
   mutabilidade `Payable` (`mut_of Payable = MMut`; chamar internamente uma função `payable`
   tem efeito em R-EFFECTS). `fun_value_ok`: só funções `public`/`external` são `payable`, e
   as que não são não usam `msg.value` (`s_uses_value`, sintático e sobre o corpo com os
   modificadores expandidos, o que cobre os argumentos de modificadores). O construtor
   ganha `cd_payable`, com a mesma verificação. A conversão implícita de `address payable`
   para `address` é `EConv` (identidade em tempo de execução).

4. **Elaboração.** `SyAddrPay`, `SxPayable` (`elab_payable`), `SxBalance` e `sk_payable`.
   `address(this)` chega como `SxEnv EvThis`: o `this` sozinho tem tipo de contrato, que vem
   com as chamadas externas. `elab_conv` rejeita conversão explícita para `address payable`
   (só `payable(e)` produz esse tipo), e `resolve` rejeita a chave `address payable`.

5. **API Haskell.** `callWith`, `queryWith`, `deployWith`, `deployAtWith`, `CallValueTx`,
   `etherBalance` e `deal`. `deal` define um saldo fora de uma transação, como a alocação
   inicial de uma rede de testes; é a única exceção à regra do ADR 0007 de que o estado só
   muda por transações, e preserva o invariante de T3 (`set_balance_ok`). O motor PBT gera
   valores para funções `payable` (`genWei`), reduz o valor em direção a 0 e mostra
   `f{value: v}(...)` nos relatórios.

## Consequências

- Exemplo `examples/Crowdfund.sol`: construtor `payable`, imutável `address payable`,
  funções `payable` com modificador, função interna que lê `msg.value`,
  `address(this).balance`, saldos de outras contas, `payable(msg.sender)` e funções que
  rejeitam valor. Os resultados dos testes Haskell foram confirmados no EVM nos dois
  geradores (`ExamplesF3bCrowdfundTest`). O motor PBT encontra uma variante com bug
  (`contribute` aceita sem registrar uma contribuição abaixo do mínimo) com o invariante
  "saldo = seed + raised" e reduz o contraexemplo a `contribute{value: 1}()`.
- O QuickChick gera `msg.value`, `address(this)` e saldos, e a função `f` gerada é
  `payable`, chamada com valor a partir de um remetente com saldo.
- A conservação de ether (teorema desejável) ainda não está provada.
- Próximo incremento, na ordem do ADR 0006: chamadas externas (com `receive`, `fallback`,
  `try`/`catch` e a chamada de baixo nível), que movem ether entre contratos.

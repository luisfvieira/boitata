# ADR 0009 — F3b, incremento 1: tipos valor, operadores e conversões

- **Status:** aceita (F3b, 2026-11-24)
- **Refina:** ADR 0006 (ordem da F3b), seções "Tipos" e "Operações auxiliares" da especificação

## Contexto

O ADR 0006 define a ordem da F3b, e o primeiro item é "larguras e conversões de inteiros".
Esse item não se separa bem do resto dos tipos valor escalares:
- as conversões explícitas envolvem `bytesM` e `address` (CE-UB, CE-Addr);
- as operações bit a bit e os deslocamentos valem para inteiros e para `bytesM`;
- na forma anotada, as conversões implícitas também são `conv`.

## Decisão

1. **Escopo do incremento.**
   - Tipos `intN` e `bytesM`.
   - Operadores unários `-` e `~` e binários `**`, `<<`, `>>`, `&`, `|` e `^`, nos modos
     checked e unchecked.
   - Conversões entre inteiros, `bytesM` e `address` (CE-Impl sem literais, CE-Int, CE-Bytes,
     CE-UB e CE-Addr).
   - Acesso a um byte de `bytesM` (`Panic(0x32)` fora da faixa).
   - O condicional `?:`.
   - `type(T).min`/`max` e `b.length` de `bytesM` já são literais na forma anotada (a
     elaboração os calcula) e não precisam de construtor.

   Os demais tipos valor seguem com a estrutura a que pertencem: enums com structs e
   declarações de tipos, tipos de contrato com chamadas externas, e `address payable` com
   ether. Funções com mais de um retorno continuam fora, porque dependem de tuplas.

2. **Sintaxe anotada.**
   - `EUn op τ m e` passa a ter tipo e modo, como na especificação (`⊖_{m,τ}`).
   - `EConv τ1 τ2 e` guarda o tipo de origem, que a semântica `conv(τ1, τ2, z)` exige.
   - `EByteAt M e1 e2` guarda `M`.
   - `ECond e0 e1 e2` é o condicional, que não forma grupo para R-EFFECTS.

3. **Tipos dos operadores em funções booleanas** (`unop_ty`, `binop_ty`, `conv_ok`, em
   `Values.v`). Cada regra de tipagem (T-Un, T-Bin, T-Conv) fica genérica sobre elas, e os
   lemas de segurança (`unop_safe`, `binop_safe`, `conv_safe`) são provados uma vez em
   `Values.v`. Com isso, a prova de T3 ganhou um caso por construtor de expressão, e não um
   por operador. A semântica de `conv` só está definida quando `conv_ok` vale, como na
   especificação.

4. **Definições eficientes com lemas de fidelidade.** O interpretador não pode calcular `2^z`
   nem `z1^z2` quando `z2` vem de um `uint256` qualquer. Por isso:
   - `shl` e `shr` dão direto o resultado quando o deslocamento passa da largura;
   - `pow_int` usa o resultado conhecido para `|z1| <= 1`, estoura em checked e usa
     exponenciação modular (`Zpow_mod` do Stdlib) em unchecked.

   Os lemas `shl_spec`, `shr_spec` e `pow_int_spec` provam que essas definições coincidem com
   as fórmulas da especificação. Todos fecham sem axiomas.

5. **Base de confiança.**
   - `Z.land`, `Z.lor` e `Z.lxor` passam a ser realizados por `.&.`, `.|.` e `xor` do
     `Data.Bits` sobre `Integer`, que operam em complemento de dois de precisão infinita como
     o Stdlib.
   - Cada um tem uma propriedade no teste Haskell contra uma implementação de referência bit a
     bit (inclusive negativos e números de 300 bits).
   - Deslocamentos e potências não pediram realizadores novos.

6. **Exemplo e confirmação no EVM.** `examples/ValueTypes.sol` exercita cada construção. A
   versão anotada fica em `SolPbt.Core.Examples`, e os resultados esperados em
   `hs/solpbt-core/test` são confirmados nos dois geradores por
   `tests/semantica/test/ExamplesF3b.t.sol`. Os valores de borda incluídos são `-128 / -1`,
   `-(-128)`, potências com expoente `2^200 + k`, deslocamentos além da largura, conversões
   com truncamento e extensão de sinal e índice de byte fora da faixa.

## Pendente

- **Elaboração em Rocq.** Decidir se a elaboração da forma concreta para a anotada (tipo
  comum, tipos dos literais, inserção de `conv`) é escrita e provada em Rocq. A pergunta
  vem do ADR 0006. A decisão é necessária antes da F5 (EDSL) e da F7 (parser), que produzem a
  forma anotada, e não bloqueia os próximos incrementos da F3b.

## Consequências

- Os cinco teoremas obrigatórios, a completude, `checked_no_wrap` e os lemas novos continuam
  "Closed under the global context". As provas de correção e completude do interpretador não
  mudaram: a automação por casos absorveu os construtores novos.
- O QuickChick gera contratos com `uint8`, `int8`, `bytes1` e `bytes2` e com todos os
  operadores e conversões novos. São 10 mil programas por propriedade, cerca de 65% aceitos
  pelo type checker. `prop_checked` cobre `int8` e `**`. `make -C coq qc` leva cerca de 2,5
  minutos.
- O motor PBT gera e reduz argumentos `intN` e `bytesM`.
- O benchmark do checkpoint (MyTokenM1) mede cerca de 188 mil tx/s, a mesma ordem de antes.

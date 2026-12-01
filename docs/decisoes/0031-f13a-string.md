# ADR 0031 — F13a: string

- **Status:** aceita (F13a, 2026-12-01)
- **Refina:** ADR 0004 (escopo do MiniSol: `string` opaca), ADR 0006 (formalização em
  incrementos), ADR 0010 (elaboração), ADR 0013 (fronteira da ABI), ADR 0019 (`try`),
  ADR 0020 (EDSL), ADR 0022 (parser), ADR 0023 (motor PBT)

## Contexto

Com a F12, as fases do plano acabaram, e a maior limitação de uso real era o MiniSol que o núcleo
Rocq ainda não cobria. A especificação já incluía `string` opaca desde a F1 (ADR 0004), mas o
parser rejeitava como "não suportado ainda" valores `string` fora das mensagens literais de
`require` e `revert`, e também `catch Error(string memory x)` com o nome ligado. Por isso o
`examples/MyToken.sol` não rodava. O usuário escolheu começar a F13 (completar o MiniSol no
núcleo) por `string`; tuplas, declarações de nível de arquivo e tamanhos de array dados por
constante ficam para os incrementos seguintes.

No solc 0.8.39 foram conferidos (corpus):

- `string storage` é aceito em locais e parâmetros internos;
- `mapping(string => T)` é aceito, e a especificação já o incluía;
- `==` entre strings é erro;
- `c ? "a" : "bc"` tem tipo `string memory` e não converte para `bytesM`;
- `"ab" == b`, com `b` um `bytesM`, é erro (literal à esquerda), e `b == "ab"` é aceito;
- `bytes4("ab")` é aceito, `bytes1("ab")` não;
- `string(x)` é aceito, mas o MiniSol o rejeita (R-STRING);
- um literal cujos bytes (`\xNN`) não são UTF-8 bem formado não converte para `string`. O solc
  aplica a tabela 3-7 do Unicode inteira: rejeita formas longas demais, *surrogates*,
  `F4 90..` e acima, e `C0`, `C1` e `F5`–`FF`. Para `bytesM` o literal converte;
- `string(hex"ff")` também é rejeitado.

No EVM, nos dois geradores (`tests/semantica/test/Strings.t.sol`):

- a cópia de storage para memória e de storage para storage não acompanha gravações posteriores;
- `delete` e `pop` deixam `""`, mesmo numa string longa;
- chaves que diferem por um byte nulo são distintas;
- `bytes4 b = "ab"` é `0x61620000`;
- a ABI não valida UTF-8 nos argumentos;
- a mensagem de `require` é avaliada mesmo com a condição verdadeira;
- `catch Error(string memory why)` liga a mensagem;
- um parâmetro `string indexed` vira o keccak256 dos bytes;
- o getter de `string[]` fora da faixa reverte sem dados.

## Decisão

1. **`string` é um tipo valor na forma anotada.** `ty` ganha `TString`, e `value` ganha
   `VStr s`, com `s` a `string` do Rocq. Cada `ascii` é um byte, e a extração dá uma `String`
   do Haskell com um `Char` de 0 a 255 por byte. Uma local `string memory` e uma variável de
   estado `string` têm o mesmo tipo `TString`. O valor fica direto na local, como folha no
   storage e como componente de um objeto em memória. Ler uma string em storage dá o próprio
   valor, e a cópia e o compartilhamento coincidem.

   A alternativa, `TMem TString` com caminhos de storage como para structs, seguiria a
   Parte II ao pé da letra, mas exigiria casos especiais em toda a maquinaria de heap, cópia e
   valores profundos. As duas leituras coincidem porque nada altera uma string depois de
   criada (R-STRING) e porque não há ponteiros `string storage`. Daí a restrição nova
   **R-STRING-STORAGE**: uma local, um parâmetro ou um retorno `string` é sempre
   `string memory`. O parser a confere (`restrict/string-storage-pointer`,
   `restrict/string-storage-param`), e `resolve_l` também rejeita `SyString` sem `SyMem`.

   Os tipos valor do Solidity passam a ser `is_word` = tipo valor e não `string`. São os que
   `==` e `!=`, o condicional (R-TERNARY-REF), `keccak256` (R-KECCAK-VALUE) e `immutable`
   aceitam, e os que `trad` traduz por `enc`/`dec`. Uma string passa por `trad` como está. A
   chave de mapeamento `string` é `str_key`: os bytes em base 256 depois de um `1`, uma função
   injetiva.

2. **Mensagens.** O `rmsg` (nenhuma mensagem, ou um literal) foi trocado por `option expr`:
   `SRequire e m` e `SRevert m`, com a mensagem de tipo `string` (M-Msg). S-Req avalia a
   condição e depois a mensagem, mesmo quando a condição é verdadeira. A condição e a mensagem
   formam um grupo (R-EFFECTS). `msg_data` dá `Error(s)` a partir de `VStr s`.

3. **`catch Error(string memory x)`.** A cláusula `Error` tem o nome opcional, como a de
   `Panic`. `catch_sel` liga `x` à mensagem, e a tipagem exige `x` fresco.

4. **Elaboração.** `Surface.v` ganha `SyString`, `SxStr s` e as mensagens como `option sexpr`.
   O tipo `slit(s)` é `CS s` (resultado `RStr s`), com tipo móvel `string memory`. P-Str exige
   UTF-8 bem formado (`utf8_ok`, em `Values.v`). CI-StrB converte para um `bytesM` em que o
   literal cabe, alinhado à esquerda (`str_word`, com o lema de faixa `str_word_fits`). A
   conversão explícita `bytesM("...")` segue CI-StrB. Uma constante pública `string` ganha um
   getter que devolve `string memory`. As provas de correção da elaboração foram estendidas.

5. **Provas.** Os teoremas T1 a T6 continuam sem `Admitted`. A tipagem dos valores (`val_ok`)
   já tratava `TString` pelo caso geral dos tipos valor. Os lemas que supunham inteiro ou
   booleano em todo tipo valor ganharam a premissa de que o tipo não é `TString`. O QuickChick
   gera mensagens, locais `string` e cláusulas `Error` com nome.

6. **Haskell.**
   - `SolPbt.Core.Utf8` converte entre texto e bytes, valida UTF-8 e escreve um literal. Ele
     corrige uma codificação dupla antiga: `abiEncodeString` codificava de novo em UTF-8
     mensagens que o parser já dava em bytes.
   - A EDSL ganha `Str`. Uma local, um parâmetro ou um retorno `Str` sai como `string memory`
     (`solLocTy`). As restrições viram o tipo `WordType`, com casos em `ill-typed/` (35 a 39).
     Os combinadores novos são `requireS`, `revertS` e `catchErrorAs`, mais literais com
     `OverloadedStrings`.
   - O parser lê `string`, os literais e as mensagens. `require(c, X(...))` é um erro
     customizado, a menos que `X` seja uma função do contrato.
   - O motor gera strings: vazia, ASCII curto e longo, UTF-8 com acentos e bytes quaisquer. Ele
     mantém um dicionário de strings do estado e das chamadas, e o shrinking reduz uma string
     para a vazia, metade, um byte a menos ou `a` em cada posição.
   - A ABI Haskell codifica `string` (cabeça e cauda, tópico pelo keccak dos bytes). A
     exportação para o Foundry escreve literais só para UTF-8 válido; os demais argumentos vão
     codificados.
   - O atacante gerado aceita parâmetros `string`.

7. **Exemplo.** `examples/Profiles.sol` é um registro de perfis com `ProfilesTest`, `Prober` e
   uma versão na EDSL. Os resultados esperados estão em `hs/solpbt-core/test` e foram
   confirmados no EVM em `tests/semantica/test/ExamplesF13.t.sol`. O `examples/MyToken.sol`
   passa a rodar na CLI.

## Consequências

- Saem de `pendingCases` os casos `accept/19-try-catch`, `accept/22-strings`,
  `examples/MyToken.sol`, `type/immutable-reference-type` e `type/string-equality`. Os casos
  `accept/04` e `accept/09` passam a esperar tuplas.
- Fora: `keccak256` de `string` (R-KECCAK-VALUE), comparação, comprimento, indexação,
  `string.concat`, `bytes(s)` e `string(x)` (R-STRING); `string` como ramo do condicional
  (R-TERNARY-REF) e `immutable string`.
- O dicionário do motor ainda não inclui os literais de string do programa, só as strings
  do estado inicial e as dos argumentos já gerados.

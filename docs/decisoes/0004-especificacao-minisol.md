# ADR 0004 — Especificação do MiniSol (F1): princípios, restrições e escopo

- **Status:** aceita (F1, 2026-11-22)
- **Refina:** seção 4 do PLANO (escopo do MiniSol)

## Contexto

A F1 fixa a gramática e as regras de tipos do MiniSol. Ao escrevê-las, apareceram três
problemas que a seção 4 do plano não resolve:

1. **A ordem de avaliação de expressões não é especificada no Solidity**, e os dois geradores
   de código divergem na prática. A documentação da 0.8.39 dá um exemplo: `++a + a` vale 3 no
   gerador legado e 4 no via-IR. Modificadores com vários `_` também divergem.
2. **A documentação e o compilador nem sempre concordam.** Exemplo: a documentação diz que
   enums convertem para "todos os tipos inteiros", mas o solc 0.8.39 rejeita `int256(e)`.
   Várias regras de tipo também só ficam claras testando o compilador: `uint8` não converte
   implicitamente para `int16`; `x + 300` com `x: uint8` tem tipo `uint16`; `return;` é
   proibido mesmo com retornos nomeados; imutáveis podem ser atribuídas várias vezes no
   construtor.
3. **Os exemplos do plano (MyToken, Bank) precisam de recursos fora da lista da seção 4**:
   `string`, `constant`, `immutable`, interfaces e tuplas.

## Decisão

1. **Formato.** A especificação é um documento LaTeX em `docs/semantica/minisol.tex`, ao qual a
   F2 acrescenta a semântica. A sintaxe abstrata e as regras de tipagem estão escritas para
   transcrição direta em Rocq (F3).
2. **Subconjunto fiel (P1).** Todo programa MiniSol compila no solc 0.8.39 com os dois
   geradores e tem a mesma semântica nos dois. A única exceção são os dados de revert quando
   dois membros de um grupo não ordenado falham. Onde a documentação e o compilador
   divergem, vale a interseção.
3. **Na dúvida, rejeitar (P2).** O MiniSol rejeita, com identificador `R-...`, o que é
   subespecificado ou complexo demais. A principal restrição é a **disciplina de efeitos**
   (`R-EFFECTS`, `R-SIMPLE-TARGET`, `R-ASSIGN-STMT`): atribuições são comandos, e em cada
   grupo de subexpressões de ordem não especificada há no máximo uma com efeito, e as demais
   são estáveis. Assim a semântica não precisa escolher uma ordem. As outras são
   `R-PLACEHOLDER` (um `_` por modificador, fora de laços), `R-SHADOW` (sem sombreamento,
   o que torna a resolução de nomes trivial), `R-OVERLOAD`, `R-LITERAL` (literais inteiros com
   menos de 512 bits) e outras listadas na seção 7 da especificação.
4. **Escopo.** Entram, além da seção 4: `string` opaca, `constant`, `immutable`, `interface`
   (sem herança), declarações de nível de arquivo (`struct`, `enum`, `event`, `error`),
   tuplas, `type(T).min/max`, unidades, `delete` e getters públicos. Saem
   `send`/`transfer`, que a documentação da 0.8.39 marca como obsoletos e com remoção prevista;
   transferências usam `call{value:}("")`. Os recursos fora do escopo têm identificador
   `OUT-...`.
5. **Corpus executável.** `tests/minisol/` contém casos curtos, cada um com cabeçalho
   `// solc: ok|error <trecho>` e `// minisol: ok|reject <identificador>`.
   `scripts/check-corpus.py` confere no CI os casos e os `examples/` contra o solc 0.8.39 com
   os dois geradores, verifica a coerência com P1 e exige que cada identificador citado esteja
   definido na especificação (`\rdef{...}`). O corpus é a suíte de aceitação do parser (F7) e
   do type checker (F3/F4).

## Consequências

- A conjectura de independência de ordem (seção 7.1 da especificação) passa a ser candidata a
  teorema desejável, e o teste diferencial (F9) deve comparar os dois geradores.
- Programas Solidity reais podem precisar de pequenos ajustes para entrar no MiniSol (variáveis
  temporárias em vez de efeitos aninhados, nomes sem sombreamento). As mensagens com
  identificador indicam o ajuste.
- O BlackJack com commit-reveal (F11) precisa de `keccak256`, hoje `OUT-BUILTIN`. Uma decisão
  nova deve ser tomada antes da F11.
- Ao atualizar a versão do solc, rode `scripts/check-corpus.py` primeiro. Se algum caso mudar,
  revise a especificação.

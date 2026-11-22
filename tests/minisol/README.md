# Corpus do MiniSol

Casos curtos que registram o que o MiniSol aceita e rejeita, conferidos no CI contra o solc
0.8.39 por `scripts/check-corpus.py` (com os geradores legado e via-IR). A especificação está em
`docs/semantica/minisol.tex`; as decisões, no ADR 0004.

Cada arquivo começa com um cabeçalho:

```solidity
// solc: ok | error <trecho> | legacy-error <trecho>
// minisol: ok | reject type | reject R-... | reject OUT-...
// <descrição>
```

| Diretório | solc | MiniSol | Papel |
|-----------|------|---------|-------|
| `accept/` | aceita | aceita | cobertura do escopo (seção 8.1 da especificação) |
| `type/` | rejeita | rejeita (`type`) | erros de tipo que o type checker precisa detectar |
| `restrict/` | aceita | rejeita (`R-...`) | restrições do MiniSol (seção 7 da especificação) |
| `out/` | aceita | rejeita (`OUT-...`) | recursos fora do escopo (seção 8.3) |

`solc: ok` significa aceito pelos dois geradores; `error`, rejeitado pelo gerador legado;
`legacy-error`, rejeitado só pelo legado (o via-IR aceita), o que exige uma restrição `R-...`.

Regras: um caso `minisol: ok` precisa compilar no solc (princípio P1); `reject type` só quando o
solc rejeita; todo identificador `R-...`/`OUT-...` precisa estar definido na especificação. O
corpus é também a suíte de aceitação do parser (F7) e do type checker (F3/F4).

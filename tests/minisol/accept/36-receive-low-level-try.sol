// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// receive, fallback, chamada de baixo nível e try no fragmento formalizado (ADR 0019): receive
// com modificador, fallback payable, (bool ok, ) com declaração, atribuição e descarte, try com
// returns, catch Error sem nome, catch Panic com o código e catch geral. Elaborado em
// hs/solpbt-core/test.
pragma solidity ^0.8.0;

interface IRisky {
    function run(uint256 v) external returns (uint256);
}

contract Wallet {
    uint256 public received;
    uint256 public pings;

    modifier counted() {
        received += 1;
        _;
    }

    receive() external payable counted {}

    fallback() external payable {
        pings += 1;
    }

    function forward(address to, uint256 amount) public returns (bool) {
        (bool ok, ) = to.call{value: amount}("");
        bool again;
        (again, ) = to.call("");
        to.call("");
        return ok && again;
    }

    function attempt(IRisky r, uint256 v) public returns (uint256) {
        try r.run(v) returns (uint256 out) {
            return out;
        } catch Error(string memory) {
            return 1;
        } catch Panic(uint256 code) {
            return code;
        } catch {
            return 0;
        }
    }
}

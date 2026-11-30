// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// O que o solc não avalia numa divisão (ADR 0024), embora 126 * CI não caiba em int8: com um
// divisor que não é constante; o divisor, quando o dividendo não tem valor (uma variável ou uma
// conversão explícita); um divisor com ?: de condição não constante; uma constante convertida
// (int8(CI) * 126); uma constante cujo inicializador tem conversão (K); um divisor com keccak256
// de uma variável (ADR 0026); e a conta fora de uma divisão. Em todos os casos, a conta
// transborda na execução.
pragma solidity ^0.8.0;

contract C {
    int8 constant CI = -7;
    int8 constant K = int8(3);

    function divisorNotConstant(int8 x) public pure returns (int8) {
        return (126 * CI) / x;
    }

    function dividendVariable(int8 x) public pure returns (int8) {
        return x / (126 * CI);
    }

    function dividendConversion() public pure returns (int8) {
        return int8(1) / (126 * CI);
    }

    function divisorCond(int8 x, bool b) public pure returns (int8) {
        return 2 / (b ? 126 * CI : x);
    }

    function convertedConstant(int8 x) public pure returns (int8) {
        return (x + int8(CI) * 126) / 2;
    }

    function constantWithConversion(int8 x) public pure returns (int8) {
        return (x + 50 * K) / 2;
    }

    function keccakDivisorNotConstant(int8 x) public pure returns (int8) {
        return (x + 126 * CI) / int8(uint8(uint256(keccak256(abi.encode(x)))));
    }

    function noDivision() public pure returns (int8) {
        return 126 * CI + 1;
    }
}

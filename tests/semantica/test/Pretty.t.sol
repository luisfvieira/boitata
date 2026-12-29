// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.27;

import {Base} from "./Base.sol";

/// Precedência e associatividade das formas que o pretty-printer escreve sem parênteses (F6,
/// ADR 0021; hs/solpbt-syntax/test/Unit.hs). Cada função usa exatamente o texto impresso, e os
/// argumentos distinguem a leitura certa das outras. As expressões usam parâmetros, para que o
/// cálculo seja feito na execução.
contract PrettyPrecedence {
    function shiftAdd(uint256 a, uint256 b, uint256 c) external pure returns (uint256) {
        return a + b << c;
    }

    function bitwise(uint256 a, uint256 b, uint256 c, uint256 d) external pure returns (uint256) {
        return a | b ^ c & d;
    }

    function bitwiseEq(uint256 a, uint256 b, uint256 c) external pure returns (bool) {
        return a & b == c;
    }

    function leftAssoc(uint256 a, uint256 b, uint256 c) external pure returns (uint256, uint256) {
        return (a - b - c, a * b % c);
    }

    function powRight(uint256 a, uint256 b, uint256 c) external pure returns (uint256) {
        return a ** b ** c;
    }

    function andOr(bool a, bool b, bool c) external pure returns (bool) {
        return a || b && c;
    }

    function compareEq(uint256 a, uint256 b, uint256 c, uint256 d) external pure returns (bool) {
        return a < b == c < d;
    }

    function condRight(bool a, uint256 b, bool c, uint256 d, uint256 e) external pure returns (uint256) {
        return a ? b : c ? d : e;
    }

    function negNeg(int256 a) external pure returns (int256, int256, int256) {
        return (-(-a), (-a) ** 2, -a ** 2);
    }

    function newIndex(uint256 n) external pure returns (uint256) {
        return (new uint256[](n))[0] + (new uint256[](n)).length;
    }
}

contract PrettyTest is Base {
    PrettyPrecedence internal p;

    function setUp() public {
        p = new PrettyPrecedence();
    }

    /// + liga mais que <<, que liga mais que &, ^ e | (nessa ordem), e & liga mais que ==
    /// (ao contrário do C): 1 + 1 << 2 = 8, 0 | 1 ^ 1 & 0 = 1 e 6 & 3 == 2.
    function test_precedenceBitwiseShift() public {
        expectReturn(address(p), abi.encodeCall(PrettyPrecedence.shiftAdd, (1, 1, 2)), abi.encode(uint256(8)));
        expectReturn(address(p), abi.encodeCall(PrettyPrecedence.bitwise, (0, 1, 1, 0)), abi.encode(uint256(1)));
        expectReturn(address(p), abi.encodeCall(PrettyPrecedence.bitwiseEq, (6, 3, 2)), abi.encode(true));
    }

    /// - e % associam à esquerda (10 - 3 - 4 = 3, 10 * 3 % 4 = 2, e não 30), ** à direita
    /// (2 ** 3 ** 2 = 512), && liga mais que || e < mais que ==.
    function test_precedenceAssociativity() public {
        expectReturn(address(p), abi.encodeCall(PrettyPrecedence.leftAssoc, (10, 3, 4)),
            abi.encode(uint256(3), uint256(2)));
        expectReturn(address(p), abi.encodeCall(PrettyPrecedence.powRight, (2, 3, 2)), abi.encode(uint256(512)));
        expectReturn(address(p), abi.encodeCall(PrettyPrecedence.andOr, (true, false, false)), abi.encode(true));
        expectReturn(address(p), abi.encodeCall(PrettyPrecedence.compareEq, (1, 2, 3, 4)), abi.encode(true));
    }

    /// O condicional associa à direita; -(-a) e (-a) ** 2; o menos unário liga mais que **
    /// (-a ** 2 é (-a) ** 2, e não -(a ** 2), embora o impressor ponha os parênteses); um new
    /// indexado entre parênteses.
    function test_precedenceCondUnaryNew() public {
        expectReturn(address(p), abi.encodeCall(PrettyPrecedence.condRight, (false, 1, true, 2, 3)),
            abi.encode(uint256(2)));
        expectReturn(address(p), abi.encodeCall(PrettyPrecedence.negNeg, (-3)),
            abi.encode(int256(-3), int256(9), int256(9)));
        expectReturn(address(p), abi.encodeCall(PrettyPrecedence.newIndex, (2)), abi.encode(uint256(2)));
    }
}

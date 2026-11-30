// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

import {Base} from "./Base.sol";

/// Atribuição composta `lv op= e` (ADR 0027): os dois geradores avaliam `e` antes do lugar
/// `lv`, avaliam o lugar uma vez e só depois leem, operam e gravam.
contract CompoundTarget {
    mapping(uint256 => uint256) public m;
    uint256 public calls;

    function failKey() external pure returns (uint256) {
        revert("key");
    }

    function next() internal returns (uint256) {
        calls += 1;
        return calls;
    }

    /// O lugar reverte com Error("key"); `30 ** p` transborda quando p = 113.
    function rhsAndPlaceFail(uint256 p) external {
        m[this.failKey()] += 30 ** p;
    }

    /// `e` é 0 e não falha; o lugar falha antes da divisão por zero.
    function placeBeforeOp(uint256 d) external {
        m[this.failKey()] /= d;
    }

    function bumpOnce() external {
        m[next()] += 5;
    }
}

contract CompoundTest is Base {
    CompoundTarget internal c;

    function setUp() public {
        c = new CompoundTarget();
    }

    /// Com as duas partes falhando, vale a falha de `e` (Panic(0x11)); com só o lugar falhando,
    /// a dele.
    function test_rhsBeforePlace() public {
        expectRevert(address(c), abi.encodeCall(c.rhsAndPlaceFail, (113)), panicData(0x11));
        expectRevert(address(c), abi.encodeCall(c.rhsAndPlaceFail, (1)), errorData("key"));
        expectRevert(address(c), abi.encodeCall(c.placeBeforeOp, (0)), errorData("key"));
    }

    /// O índice do lugar é avaliado uma vez só.
    function test_placeOnce() public {
        c.bumpOnce();
        require(c.calls() == 1, "calls");
        require(c.m(1) == 5 && c.m(2) == 0, "m");
    }
}

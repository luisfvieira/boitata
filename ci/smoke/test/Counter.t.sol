// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.0;

import {Counter} from "../src/Counter.sol";

/// Sem forge-std, de propósito: o teste diferencial (F9) vai gerar testes
/// neste mesmo formato mínimo. Espelha os casos de coq/Hello.v.
contract CounterTest {
    Counter c;

    function setUp() public {
        c = new Counter();
    }

    function test_add() public {
        c.add(1);
        c.add(2);
        require(c.count() == 3, "1 + 2 != 3");
    }

    function test_checkedOverflowReverts() public {
        c.add(type(uint256).max);
        (bool ok,) = address(c).call(abi.encodeCall(Counter.add, (1)));
        require(!ok, "max + 1 should revert");
        require(c.count() == type(uint256).max, "state changed after revert");
    }

    function test_uncheckedWraps() public {
        c.add(type(uint256).max);
        c.addUnchecked(1);
        require(c.count() == 0, "max + 1 should wrap to 0");
    }
}

// SPDX-License-Identifier: UNLICENSED
// solc: ok
// minisol: ok
// Chamada de baixo nível: com e sem valor, com declaração, atribuição ou descarte do resultado.
pragma solidity ^0.8.0;

contract LowLevelCall {
    event Sent(address to, uint256 amount, bool ok);

    function sendTo(address to, uint256 amount) public {
        (bool ok, ) = to.call{value: amount}("");
        emit Sent(to, amount, ok);
    }

    function sendOrRevert(address payable to) public payable {
        (bool ok, ) = to.call{value: msg.value}("");
        require(ok, "transfer failed");
    }

    function ping(address to) public returns (bool ok) {
        (ok, ) = to.call("");
    }

    function fireAndForget(address to) public {
        to.call{value: 1}("");
    }
}

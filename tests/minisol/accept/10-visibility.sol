// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// public, external, internal e private; external só via this; atribuição simples de chamada com efeito.
pragma solidity ^0.8.0;

contract Visibility {
    uint256 public visible;
    uint256 internal hidden;
    uint256 private secret;

    function pub() public returns (uint256) {
        hidden = helper(1);
        return hidden;
    }

    function ext() external returns (uint256) {
        secret = pub();
        return secret;
    }

    function viaThis() public returns (uint256) {
        return this.ext();
    }

    function helper(uint256 v) internal pure returns (uint256) {
        return v + 1;
    }

    function priv() private view returns (uint256) {
        return secret;
    }

    function readPriv() public view returns (uint256) {
        return priv();
    }
}

// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

/// Cheatcodes do Foundry usados nos testes (sem forge-std).
interface Vm {
    struct Log {
        bytes32[] topics;
        bytes data;
        address emitter;
    }

    function deal(address who, uint256 amount) external;
    function prank(address sender) external;
    function warp(uint256 timestamp) external;
    function recordLogs() external;
    function getRecordedLogs() external returns (Log[] memory);
}

/// Base dos testes: verificação de resultados e de dados de revert de chamadas externas.
abstract contract Base {
    Vm internal constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function panicData(uint256 code) internal pure returns (bytes memory) {
        return abi.encodeWithSignature("Panic(uint256)", code);
    }

    function errorData(string memory reason) internal pure returns (bytes memory) {
        return abi.encodeWithSignature("Error(string)", reason);
    }

    function same(bytes memory a, bytes memory b) internal pure returns (bool) {
        return keccak256(a) == keccak256(b);
    }

    /// A chamada termina normalmente e devolve exatamente `expected` (codificado em ABI).
    function expectReturn(address target, bytes memory callData, bytes memory expected) internal {
        (bool ok, bytes memory ret) = target.call(callData);
        require(ok, "expected success");
        require(same(ret, expected), "unexpected return value");
    }

    /// A chamada reverte com exatamente os dados `expected`.
    function expectRevert(address target, bytes memory callData, bytes memory expected) internal {
        (bool ok, bytes memory ret) = target.call(callData);
        require(!ok, "expected revert");
        require(same(ret, expected), "unexpected revert data");
    }

    function expectPanic(address target, bytes memory callData, uint256 code) internal {
        expectRevert(target, callData, panicData(code));
    }
}

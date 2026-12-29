// SPDX-License-Identifier: Apache-2.0
// solc: ok
// minisol: ok
// Eventos de contrato, de arquivo e de interface (qualificado); indexed; argumentos convertidos implicitamente.
pragma solidity ^0.8.0;

interface ITransfers {
    event Moved(address indexed from, uint256 amount);
}

event Logged(string message);

contract Events {
    event Changed(address indexed who, uint256 indexed oldValue, uint256 newValue, string note);

    uint256 public value;

    function set(uint256 v) public {
        emit Changed(msg.sender, value, v, "set");
        value = v;
    }

    function qualified(uint256 amount) public {
        emit ITransfers.Moved(msg.sender, amount);
    }

    function fileLevel() public {
        emit Logged("hello");
    }

    function widened(uint8 small) public {
        emit Changed(msg.sender, small, small, "");
    }
}

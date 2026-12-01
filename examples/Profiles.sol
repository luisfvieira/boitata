// SPDX-License-Identifier: MIT
pragma solidity ^0.8.27;

/// Strings (F13a, ADR 0031): variável de estado, campos de struct e elementos de array
/// `string`, mapeamento com chave `string`, parâmetros e retornos `string memory`, literais e
/// constante, um evento com `string` (inclusive `indexed`), um erro com `string`, mensagens de
/// `require` e de `revert` vindas de variáveis e `catch Error(string memory why)`. Os resultados
/// esperados estão em hs/solpbt-core/test e, confirmados no EVM, em
/// tests/semantica/test/ExamplesF13.t.sol.
contract Profiles {
    struct Profile {
        string name;
        string bio;
        uint32 updates;
    }

    string public constant VERSION = "profiles-1";
    string public lastName;
    mapping(address => Profile) public profiles;
    mapping(string => address) public ownerOf;
    string[] public names;

    event Registered(address indexed who, string indexed name, string bio);
    error NameTaken(string name, address owner);

    /// Registra (ou troca) o nome de quem chama; um nome tem um dono só.
    function register(string memory name, string memory bio) public {
        address current = ownerOf[name];
        if (current != address(0)) revert NameTaken(name, current);
        ownerOf[profiles[msg.sender].name] = address(0);
        profiles[msg.sender] = Profile(name, bio, profiles[msg.sender].updates + 1);
        ownerOf[name] = msg.sender;
        names.push(name);
        lastName = name;
        emit Registered(msg.sender, name, bio);
    }

    /// Apaga o perfil de quem chama e libera o nome.
    function clear() public {
        ownerOf[profiles[msg.sender].name] = address(0);
        delete profiles[msg.sender];
    }

    function nameOf(address who) public view returns (string memory) {
        return profiles[who].name;
    }

    function count() public view returns (uint256) {
        return names.length;
    }

    /// Reverte com a mensagem dada se o perfil de `who` não é dono do próprio nome.
    function check(address who, string memory reason) public view {
        require(ownerOf[profiles[who].name] == who, reason);
    }

    function fail(string memory reason) public pure {
        revert(reason);
    }
}

/// Chama `Profiles.fail` e guarda a mensagem do revert.
contract Prober {
    Profiles public target;
    string public lastError;

    constructor(Profiles t) {
        target = t;
    }

    function probe(string memory reason) public {
        try target.fail(reason) {
            lastError = "";
        } catch Error(string memory why) {
            lastError = why;
        }
    }
}

/// Invariante que vale em qualquer sequência: o dono do último nome registrado, se houver, tem
/// esse nome no perfil (um nome só tem dono enquanto é o nome do perfil dele).
contract ProfilesTest {
    Profiles public profiles;

    constructor(Profiles p) {
        profiles = p;
    }

    function invariant_lastNameOwner() public view returns (bool) {
        address owner = profiles.ownerOf(profiles.lastName());
        if (owner == address(0)) return true;
        try profiles.check(owner, "inconsistent") {
            return true;
        } catch {
            return false;
        }
    }
}

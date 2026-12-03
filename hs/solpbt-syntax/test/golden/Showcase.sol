// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

struct Box {
    Phase phase;
    IRunner.Job job;
}

enum Phase { Init, Done }

event Boxed(address indexed, Phase);

error Full(uint256);

interface IRunner {
    struct Job {
        Kind kind;
        uint256 n;
    }

    enum Kind { Slow, Fast }

    event Ran(uint256);

    error Busy(uint256);

    function run(uint256 v) external payable returns (uint256 out);

    function pair() external view returns (uint256, bool);

    function job() external view returns (Job memory);
}

contract Showcase {
    uint256 public constant LIMIT = 10;
    string public constant NAME = "show";

    struct Pair {
        uint256 a;
        bool b;
    }

    enum Mode { Off, On }

    event Done(uint256 indexed, Mode);

    error Bad(uint256);

    address public immutable owner;
    Pair pair;
    uint256[] public items;
    mapping(address => uint256) private credit;
    Mode public mode;
    bytes4 public tag = 0x0000000a;
    string public label = "caf\xc3\xa9";
    mapping(string => uint256) public byName;

    modifier atMost(uint256 v) {
        require(v <= LIMIT, "too big\x0a");
        _;
    }

    constructor() payable {
        owner = msg.sender;
    }

    receive() external payable {
        credit[msg.sender] += msg.value;
    }

    fallback() external {
        revert Bad(0);
    }

    function precedence(uint256 x, uint256 y) public pure returns (uint256 r) {
        r = (x + y) * 2 ** 3 ** 1;
        r = r - (x - y);
        r = r + 1 << 2;
        r = r | x ^ y & 7;
        bool c = r & 1 == 0 || x < y && !(y >= 3);
        r = c ? x : c && c ? y : 0;
        int256 s = -(-int256(x));
        s = (-s) ** 2;
        r = r + (new uint256[](3))[0];
        r = r + uint256(type(uint8).max);
    }

    function branches(uint256 x) public pure returns (uint256 r) {
        if (x > 1)
            if (x > 2)
                r = 1;
            else {}
        else
            r = 2;
        if (x == 0) {
            r = 3;
        } else if (x == 1) {
            r = 4;
        } else {
            r = 5;
        }
        while (x > 0)
            x -= 1;
        while (true) {
            unchecked {
                r += 1;
            }
            if (r > 100)
                break;
            if (r < 50)
                continue;
            break;
        }
        require(r < 1000, "tab\x09here, \"quoted\" and \\ backslash");
        assert(r != 7);
    }

    function store(uint256 k) public atMost(k) {
        Pair storage p = pair;
        p.a = k;
        p.b = true;
        uint256[] memory m = new uint256[](k);
        m[0] = items.length;
        items.push(k);
        items.push();
        items.pop();
        mode = Mode.On;
        delete pair;
        note(k);
    }

    function strings(string memory s) public returns (string memory r) {
        label = s;
        byName[s] = 1;
        byName["key"] = 2;
        tag = "ab";
        require(byName[s] > 0, s);
        r = NAME;
    }

    function note(uint256 k) private {
        emit Done(k, mode);
    }

    function calls(IRunner r, address payable to) public payable {
        (bool ok, ) = to.call{value: 1}("");
        if (!ok)
            revert();
        (ok, ) = to.call("");
        to.call("");
        try r.run{value: 0}(1) returns (uint256 out) {
            emit Done(out, Mode.Off);
        } catch Error(string memory reason) {
            revert(reason);
        } catch Panic(uint256 code) {
            require(code != 0, Bad(code));
        } catch {}
        r.run(address(this).balance);
    }

    function minmax(uint256 x, uint256 y) internal pure returns (uint256, uint256) {
        if (x < y)
            return (x, y);
        return (y, x);
    }

    function tuples(IRunner r) public view returns (uint256 lo, bool ok) {
        (uint256 a, ) = minmax(3, 1);
        (uint8 b, uint256 c) = (7, a);
        (lo, ok) = r.pair();
        (a, , c) = (c, uint256(b), a);
        return (a + lo, ok);
    }

    function qualified(IRunner r) public returns (uint256) {
        IRunner.Job memory j = r.job();
        Box memory bx = Box(Phase.Done, IRunner.Job(IRunner.Kind.Fast, j.n));
        if (bx.job.kind == IRunner.Kind.Slow)
            revert IRunner.Busy(j.n);
        require(bx.phase == Phase.Done, Full(1));
        emit IRunner.Ran(j.n);
        emit Boxed(msg.sender, type(Phase).max);
        Showcase.Mode m = Showcase.Mode.On;
        return uint256(type(IRunner.Kind).max) + uint256(m);
    }
}

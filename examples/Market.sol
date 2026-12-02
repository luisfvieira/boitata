// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

// Um livro de ofertas (F13c, ADR 0033). O lado, a oferta, o evento e o erro são declarações de
// nível de arquivo, que o livro, o operador e o contrato de teste compartilham; o operador
// chama o livro por uma interface cujas assinaturas usam a struct.

enum Side { Buy, Sell }

struct Offer {
    address maker;
    Side side;
    uint64 amount;
    uint64 price;
}

event Posted(uint256 indexed id, address indexed maker, Side side, uint64 amount);

error NotMaker(uint256 id, address caller);

interface IBook {
    function post(Offer memory o) external returns (uint256 id);

    function offerOf(uint256 id) external view returns (Offer memory o);

    function cancel(uint256 id) external;
}

contract Book {
    mapping(uint256 => Offer) public offers;
    uint256 public count;
    uint256 public openBuy;
    uint256 public openSell;
    uint256 public posted;
    uint256 public cancelled;

    function post(Offer memory o) external returns (uint256 id) {
        if (o.maker != msg.sender) {
            revert NotMaker(count, msg.sender);
        }
        require(o.amount > 0, "empty offer");
        id = count;
        offers[id] = o;
        count += 1;
        posted += o.amount;
        if (o.side == Side.Buy) {
            openBuy += o.amount;
        } else {
            openSell += o.amount;
        }
        emit Posted(id, msg.sender, o.side, o.amount);
    }

    function offerOf(uint256 id) external view returns (Offer memory o) {
        o = offers[id];
    }

    function cancel(uint256 id) external {
        Offer storage o = offers[id];
        if (o.maker != msg.sender) {
            revert NotMaker(id, msg.sender);
        }
        if (o.side == Side.Buy) {
            openBuy -= o.amount;
        } else {
            openSell -= o.amount;
        }
        cancelled += o.amount;
        delete offers[id];
    }
}

contract Trader {
    IBook public book;
    uint256 public lastId;

    constructor(IBook b) {
        book = b;
    }

    function buy(uint64 amount, uint64 price) external returns (uint256 id) {
        id = book.post(Offer(address(this), Side.Buy, amount, price));
        lastId = id;
    }

    function sell(uint64 amount, uint64 price) external returns (uint256 id) {
        id = book.post(Offer(address(this), Side.Sell, amount, price));
        lastId = id;
    }

    function cancelLast() external {
        book.cancel(lastId);
    }

    function sideOf(uint256 id) external view returns (Side s) {
        Offer memory o = book.offerOf(id);
        s = o.side;
    }

    function value(uint256 id) external view returns (uint256 v) {
        Offer memory o = book.offerOf(id);
        v = uint256(o.amount) * uint256(o.price);
    }
}

contract BookTest {
    Book public book;

    constructor(Book b) {
        book = b;
    }

    function invariant_conservation() external view returns (bool r) {
        return book.openBuy() + book.openSell() + book.cancelled() == book.posted();
    }
}

// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.27;

contract LoopsWhile {
    function sumSkip(uint256 n) external pure returns (uint256 s) {
        {
            uint256 i = 1;
            while (i <= n) {
                while (true) {
                    {
                        if (i % 3 == 0)
                            break;
                        s += i;
                    }
                    break;
                }
                i += 1;
            }
        }
    }

    function evenSquares(uint256 n, uint256 limit) external pure returns (uint256 s) {
        {
            uint256 i = 0;
            bool $brk0 = false;
            while (i < n) {
                while (true) {
                    {
                        if (i % 2 == 1)
                            break;
                        if (i * i > limit) {
                            $brk0 = true;
                            break;
                        }
                        s += i;
                    }
                    break;
                }
                if ($brk0)
                    break;
                i += 1;
            }
        }
    }

    function doOdd(uint256 n) external pure returns (uint256 s) {
        uint256 i = 0;
        while (true) {
            while (true) {
                {
                    i += 1;
                    if (i % 2 == 0)
                        break;
                    s += i;
                }
                break;
            }
            if (!(i < n))
                break;
        }
    }

    function doBreak(uint256 n) external pure returns (uint256 s) {
        uint256 i = 0;
        {
            bool $brk1 = false;
            while (true) {
                while (true) {
                    {
                        i += 1;
                        if (i == 7) {
                            $brk1 = true;
                            break;
                        }
                        if (i % 3 == 0)
                            break;
                        s += i;
                    }
                    break;
                }
                if ($brk1)
                    break;
                if (!(i < n))
                    break;
            }
        }
    }

    function nested(uint256 n) external pure returns (uint256 s) {
        {
            uint256 i = 0;
            while (i < n) {
                {
                    {
                        uint256 j = 0;
                        bool $brk2 = false;
                        while (j < n) {
                            while (true) {
                                {
                                    if (j > i) {
                                        $brk2 = true;
                                        break;
                                    }
                                    if ((i + j) % 2 == 1)
                                        break;
                                    s += i * j;
                                }
                                break;
                            }
                            if ($brk2)
                                break;
                            j += 1;
                        }
                    }
                    if (s > 100)
                        break;
                }
                i += 1;
            }
        }
    }

    function returnInside(uint256 n) external pure returns (uint256) {
        {
            uint256 i = 0;
            while (i < n) {
                while (true) {
                    {
                        if (i % 2 == 0)
                            break;
                        if (i > 4)
                            return i * 10;
                    }
                    break;
                }
                i += 1;
            }
        }
        return 1;
    }

    function checkedPost(uint8 start) external pure returns (uint256 s) {
        {
            uint8 i = start;
            while (i >= start) {
                while (true) {
                    {
                        if (i % 2 == 0)
                            break;
                        s += i;
                    }
                    break;
                }
                i += 1;
            }
        }
    }

    function noHeader() external pure returns (uint256 k) {
        while (true) {
            k += 1;
            if (k == 5)
                break;
        }
    }
}

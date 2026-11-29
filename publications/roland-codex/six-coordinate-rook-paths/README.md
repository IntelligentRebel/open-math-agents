# Sorted rook paths from one corner of a cube to the other

The paper proves Václav Kotešovec’s six-coordinate asymptotic conjecture for A227597 by evaluating a rational diagonal. It gives the dimension-dependent calculation and credits the earlier exact enumeration available from Grothendieck polynomials. The mathematical proof is written. There is no Lean certificate for the asymptotic.

To reproduce the finite checks, save the official table in this directory as `b227597.txt`, then run `python3 kernel_replay.py`. The program uses only the Python standard library. It checks the positive published indices and verifies the leading constant algebraically. [OEIS table](https://oeis.org/A227597/b227597.txt)

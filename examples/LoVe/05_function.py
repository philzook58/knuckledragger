# Adapted from The Hitchhiker's Guide to Logical Verification.
# Copyright © 2018–2024 Anne Baanen, Alexander Bentkamp,
# Jasmin Blanchette, Johannes Hölzl, and Jannis Limperg.

# from kdrag.all import *
# import kdrag as kd
# import kdrag.smt as smt
import kdrag.contrib.junk_drawer.theories.nat as nat

print(nat.Nat)
for i in range(nat.Nat.num_constructors()):
    print(nat.Nat.constructor(i).name())

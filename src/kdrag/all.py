"""
A convenience module to import commonly needed other modules as shorthands
"""

import kdrag as kd
import kdrag.smt as smt

from kdrag.smt import *  # noqa: F403
from kdrag import *  # noqa: F403

# import kdrag.real as real
import kdrag.solvers as solvers
import kdrag.contrib.junk_drawer.theories as thy
import kdrag.rewrite as rw
import kdrag.config as config

import kdrag.contrib.junk_drawer.theories.option as option
import kdrag.contrib.junk_drawer.theories.list as list_
import kdrag.contrib.junk_drawer.theories.set as set_
import kdrag.contrib.junk_drawer.theories.seq as seq_
import kdrag.printers.latex as latex

from kdrag.contrib.reflect2 import reflect

config.strict_define = False

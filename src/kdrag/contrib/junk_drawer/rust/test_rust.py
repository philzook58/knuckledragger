
from importlib import import_module
from kdrag.contrib.junk_drawer.rust import initialize
from kdrag.contrib.junk_drawer.rust.printer import init_proj, compile_rust
import shutil
import pytest

# https://github.com/prove-rs/z3.rs/tree/master/z3-sys
import z3

# Doesn't seem to work.
# import os
# s.environ.get('LD_LIBRARY_PATH', '') + ':' + 
#os.environ['LD_LIBRARY_PATH'] = os.path.join(os.path.dirname(z3.__file__), 'lib')
#os.environ["Z3_LIBRARY_PATH_OVERRIDE"] = so_path = os.path.join(os.path.dirname(z3.__file__), "lib")

"""
print(open("/proc/self/maps").read())
print(os.path.join(os.path.dirname(z3.__file__), "lib"))

# Shows Two libz3 being loaded. Hmm.
"""

#def test_version():
#    assert kdragrs.full_version() == z3.get_version_string()

@pytest.mark.slow
def test_id():
    initialize()
    kdragrs = import_module("kdragrs")
    x = z3.Int('x')
    #serial = x.serialize()
    x1 = kdragrs.my_id(x + 1)
    assert x1.eq(x + 1)

@pytest.mark.slow
def test_rust():
    initialize()

    import_module("kdragrs")
    try:
        shutil.rmtree("/tmp/kdrag_rust")
    except FileNotFoundError:
        pass
    init_proj()
    mymod = compile_rust("myadd", "fn myadd(x: i64, y: i64) -> i64 { x + y }")
    assert mymod.myadd(3, 4) == 7


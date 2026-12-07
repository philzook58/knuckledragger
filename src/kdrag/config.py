"""
Global configuration of Knuckledragger
"""

solver = None
admit_enabled = True
# timeout = 1000
admit_level = 50
strict_define: bool = True
# When auto or prove fails, try small by= changes and report one that works
diagnose = True

# TODO: Someday, when it is annoyingly slow to check built in theories, we can add a flag to disable them
# check_lib = True
# z3 resource-limit units allowed per ms of timeout, a deterministic backstop for
# timeouts that z3 loses (knuckledragger#159). Natively z3 does ~200-13k units/ms.
# None disables it.
rlimit_per_ms: int | None = 50_000

timing = False
perf_log = []


def perf_event(tag, data, time):
    if timing:
        perf_log.append((tag, data, time))

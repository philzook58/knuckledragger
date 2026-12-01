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
# Rename binders canonically before sending goals to z3 (see kernel.alpha_canon)
alpha_canon = True

# TODO: Someday, when it is annoyingly slow to check built in theories, we can add a flag to disable them
# check_lib = True
timing = False
perf_log = []


def perf_event(tag, data, time):
    if timing:
        perf_log.append((tag, data, time))

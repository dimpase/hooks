import HookMathlib
import HookLean.ProofAudit

set_option maxHeartbeats 0 in
run_cmd HookLean.ProofAudit.check [("../HookLean/HookLean", `HookLean), ("HookMathlib", `HookMathlib)]

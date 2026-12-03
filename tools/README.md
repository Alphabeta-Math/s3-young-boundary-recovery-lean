# Project tools

- `research-status.py` reads the current article binding, review/proof counts and actual worker cap; `--record` saves a supervisor checkpoint without changing verification state. Its raw graph flag is not a substitute for the native final graph check.
- `build-paper.sh` builds the canonical English PDF with two pdfLaTeX passes. A local TeX cache is optional; ordinary TeX Live AMS, Latin Modern and TikZ packages suffice.
- `run-workflow.sh` invokes the native driver in the separate workflow-engines checkout. Set `S3_WORKFLOW_ENGINE_DIR` to use another checkout. The launcher selects three proof teams and one shared compiler slot; the bounded native driver owns all review/proof transitions.
- `codex-worker.py` enforces the owner's GPT-6.1 Sol selection and a maximum of three concurrent Codex children. Native calls supply high reasoning and 500000-token automatic compaction. Set `S3_REAL_CODEX` to select the actual Codex executable. A project-local lock pool enforces the cap. New calls defer to older waiting launchers, preventing queue starvation without restarting live calls. This Linux/WSL launcher uses `/proc` and `fcntl`.

`evidence/launcher-fairness-smoke.json` records an isolated eight-job fake-process check of the slot limit, model argument and queued ordering. It launches no LLM agents and grants no mathematical proof credit. Compiler receipts, endpoint reviews and the continuing coordinator remain authoritative for verification.

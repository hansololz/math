"""Keep one Lean process warm so Mathlib loads once instead of on every check.

Wraps leanprover-community/repl (built in ./repl). Imports are run once and cached as an
environment; every check then elaborates only the rest of the file (~1 s instead of 15-60 s).
If a check times out or the process dies, it is restarted transparently.
"""

import json
import queue
import subprocess
import threading
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPL = HERE / "repl" / ".lake" / "build" / "bin" / "repl.exe"


def split_imports(code):
    lines = code.splitlines()
    i = 0
    while i < len(lines) and (lines[i].startswith("import ") or not lines[i].strip()):
        i += 1
    return "\n".join(lines[:i]).strip(), "\n".join(lines[i:])


class LeanRepl:
    def __init__(self, project, imports="import Mathlib", start_timeout=900):
        self.project, self.imports, self.start_timeout = Path(project), imports, start_timeout
        self.p = None
        self._start()

    def _start(self):
        if self.p:
            self.close()
        self.p = subprocess.Popen(["lake", "env", str(REPL)], cwd=self.project, stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                  text=True, encoding="utf-8", bufsize=1)
        self.q = queue.Queue()
        threading.Thread(target=self._reader, args=(self.p, self.q), daemon=True).start()
        r = self._send({"cmd": self.imports}, self.start_timeout)
        if r is None or "env" not in r:
            raise RuntimeError(f"Lean REPL failed to load imports: {r}")
        self.env = r["env"]

    @staticmethod
    def _reader(p, q):
        buf = []
        for line in p.stdout:
            if line.strip():
                buf.append(line)
            elif buf:  # a blank line ends one JSON response
                q.put("".join(buf))
                buf = []
        if buf:
            q.put("".join(buf))
        q.put(None)

    def _send(self, obj, timeout):
        self.p.stdin.write(json.dumps(obj, ensure_ascii=False) + "\n\n")
        self.p.stdin.flush()
        try:
            out = self.q.get(timeout=timeout)
        except queue.Empty:
            return None
        return json.loads(out) if out else None

    def check(self, code, timeout=300):
        """Elaborate `code` (its imports must match). Returns (ok, text, messages)."""
        imports, body = split_imports(code)
        offset = code[: code.index(body)].count("\n") if body and body in code else 0
        t = time.time()
        r = self._send({"cmd": body, "env": self.env}, timeout)
        if r is None:  # timeout or crash: restart so the next check works
            self._start()
            return False, f"Lean timed out after {timeout}s", []
        msgs = r.get("messages", [])
        lines = []
        for m in msgs:
            ln = m.get("pos", {}).get("line", 0) + offset
            col = m.get("pos", {}).get("column", 0)
            lines.append(f"file.lean:{ln}:{col}: {m.get('severity')}: {m.get('data', '')}")
        if "message" in r and not msgs:  # REPL-level error
            lines.append(f"file.lean:0:0: error: {r['message']}")
        text = "\n".join(lines)
        ok = not any(m.get("severity") == "error" for m in msgs) and "message" not in r
        return ok, text, msgs

    def close(self):
        try:
            self.p.kill()
        except Exception:
            pass

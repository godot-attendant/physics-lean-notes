"""Verify both exact implementations before executing. No source is accepted by name alone."""
import ast, hashlib, re
from pathlib import Path
def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()

def patched(text, diff):
    cur = 0
    for block in re.split(r"^@@[^\n]*\n", diff, flags=re.M):
        lines = block.splitlines()
        assert all(not line or line[0] in " +-" for line in lines)
        old, new = ("".join(line[1:]+"\n" for line in lines if line and line[0] in " "+sign)
                    for sign in ("-", "+"))
        pos = text.index(old, cur)
        text = text[:pos]+new+text[pos+len(old):]
        cur = pos+len(new)
    return text

def get(url):
    import urllib.request
    request = urllib.request.Request(url, headers={"User-Agent":"hidden-halo-repro"})
    with urllib.request.urlopen(request,timeout=60) as f:
        return f.read().decode().replace("\r\n","\n")
def fetch():
    import json
    base = get("https://raw.githubusercontent.com/gammapy/gammapy/a2fba6e835577559d2fb683651c11763ff2cd86f/gammapy/astro/darkmatter/utils.py")
    comment = get("https://api.github.com/repos/gammapy/gammapy/issues/comments/7658678454")
    diff = json.loads(comment)["body"].replace("\r\n","\n").split("\x60\x60\x60diff\n")[1].split("\x60\x60\x60")[0]
    return base, diff

def exact_classes(cache=None):
    from gammapy.astro.darkmatter import JFactory
    import gammapy, inspect
    if gammapy.__version__ != "2.2":
        raise RuntimeError("Use gammapy 2.2")
    if cache is None:
        base, diff = fetch()
    else:
        base, diff = (Path(cache, name).read_text(encoding="utf-8-sig")
                      for name in ["reference.py", "comment.diff"])
    def check(text, expected):
        if digest(text) != expected:
            raise ValueError(f"Unexpected content {digest(text)}, expected {expected}")
    check(base, "742812e5c9ef917c628410be7d919bb76a3b098c72612cea12577ae9afaeaaca")
    check(diff, "950263a97722615c52f8e529075edeac8b8f9c779d989516ddf75a49037f934c")
    result = patched(base, diff)
    check(result, "deba12c3d8311e203b88ea56122a1a4aaa97166156ff5590a24fc753bb343623")
    def class_ast(code):
        node, = [c for c in ast.parse(code).body
                 if isinstance(c,ast.ClassDef) and c.name == "JFactory"]
        assert ast.get_docstring(node)
        return ast.dump(ast.Module(body=node.body[1:], type_ignores=[]))
    installed = Path(inspect.getsourcefile(JFactory)).read_text(encoding="utf-8")
    if class_ast(installed) != class_ast(base):
        raise RuntimeError("Installed methods do not match pinned upstream")
    namespace = {"__name__":"reviewed_comment"}
    exec(compile(result, "reviewed_comment.py", "exec"), namespace)
    return {"release": JFactory, "proposal": namespace["JFactory"]}

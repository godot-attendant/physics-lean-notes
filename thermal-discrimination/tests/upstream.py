import ast,inspect,pathlib,cirq,sys
base=pathlib.Path(sys.argv[1])/'cirq-core'/'cirq'
files=[base/'ops'/'common_channels.py',base/'qis'/'channels.py']
print(cirq.__version__)
for i,func,cls in [(0,"_kraus_","GeneralizedAmplitudeDampingChannel"),(1,"kraus_to_choi",None)]:
 def extract(src):
    nodes=ast.parse(src)
    if cls:
        nodes=next(a for a in nodes.body if isinstance(a,ast.ClassDef) and a.name==cls)
    x=next(a for a in nodes.body if isinstance(a,ast.FunctionDef) and a.name==func)
    return ast.dump(x,include_attributes=False)
 obj=cirq.GeneralizedAmplitudeDampingChannel if cls else cirq.kraus_to_choi
 installed=pathlib.Path(inspect.getfile(obj)).read_text(encoding='utf8')
 upstream=files[i].read_text(encoding="utf8")
 same=extract(installed)==extract(upstream)
 print(func,same)
 assert same

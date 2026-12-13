#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Remove AMDGPU ABI hints that contradict the function's own intrinsic calls.

Usage: strip_abi_hints.py IN.ll OUT.ll

LLVM's AMDGPUUsage ("amdgpu-no-workitem-id-x" and the attributes documented as "the same as"
it) defines a function that carries `"amdgpu-no-<X>"` and calls the intrinsic of <X> as
undefined behaviour. `AMDGPUAttributorPass` nevertheless adds `"amdgpu-no-workitem-id-x"` (and
`"amdgpu-no-workgroup-id-x"`) to kernels that call the X intrinsic, because the X IDs are always
initialized for entry functions (docs/investigations/amdgpu-no-workitem-id-x.md). This script
makes the IR legal under the documented semantics: for each `define` whose body calls the
intrinsic of a hint, it removes that hint from the function's attributes. A shared attribute
group is copied to a new group number first, so other functions keep their attributes.

The script prints one line per removal to stderr and changes nothing else. The same table is in
`RjLLVM/LLVM/SourceGate.lean` (`hintTable`), which `rjtv` runs on every input.
"""
import re
import sys

# intrinsic name (after `llvm.amdgcn.`) -> the hint it contradicts (AMDGPUUsage).
HINTS = {
    "workitem.id.x": "amdgpu-no-workitem-id-x",
    "workitem.id.y": "amdgpu-no-workitem-id-y",
    "workitem.id.z": "amdgpu-no-workitem-id-z",
    "workgroup.id.x": "amdgpu-no-workgroup-id-x",
    "workgroup.id.y": "amdgpu-no-workgroup-id-y",
    "workgroup.id.z": "amdgpu-no-workgroup-id-z",
    "cluster.id.x": "amdgpu-no-cluster-id-x",
    "cluster.id.y": "amdgpu-no-cluster-id-y",
    "cluster.id.z": "amdgpu-no-cluster-id-z",
    "dispatch.ptr": "amdgpu-no-dispatch-ptr",
    "implicitarg.ptr": "amdgpu-no-implicitarg-ptr",
    "dispatch.id": "amdgpu-no-dispatch-id",
    "queue.ptr": "amdgpu-no-queue-ptr",
    "lds.kernel.id": "amdgpu-no-lds-kernel-id",
}

GROUP = re.compile(r'^attributes #(\d+) = \{ (.*) \}$')
DEFINE = re.compile(r'^define .*@([-\w.$]+)\(')
CALL = re.compile(r'@llvm\.amdgcn\.([\w.]+)\(')


def main():
    src, dst = sys.argv[1], sys.argv[2]
    lines = open(src, encoding="utf-8").read().split("\n")
    groups = {}
    for i, l in enumerate(lines):
        m = GROUP.match(l)
        if m:
            groups[int(m.group(1))] = (i, m.group(2))
    next_group = max(groups, default=-1) + 1
    users = {}
    for l in lines:
        if DEFINE.match(l):
            for g in re.findall(r'#(\d+)', l.split(")")[-1]):
                users.setdefault(int(g), []).append(l)
    i = 0
    new_groups = []
    while i < len(lines):
        m = DEFINE.match(lines[i])
        if not m:
            i += 1
            continue
        name, head = m.group(1), i
        j = i + 1
        calls = set()
        while j < len(lines) and lines[j] != "}":
            calls.update(CALL.findall(lines[j]))
            j += 1
        bad = {HINTS[c] for c in calls if c in HINTS}
        tail = lines[head].rsplit(")", 1)
        for g in [int(x) for x in re.findall(r'#(\d+)', tail[1])] if len(tail) == 2 else []:
            if g not in groups:
                continue
            gi, body = groups[g]
            keep = [a for a in body.split(" ") if a.strip('"') not in bad]
            if len(keep) == len(body.split(" ")):
                continue
            removed = sorted(set(body.split(" ")) - set(keep))
            new_body = " ".join(keep)
            if len(users.get(g, [])) > 1:
                ng = next_group
                next_group += 1
                new_groups.append(f"attributes #{ng} = {{ {new_body} }}")
                tail[1] = re.sub(rf'#{g}\b', f'#{ng}', tail[1])
                lines[head] = ")".join(tail)
                print(f"strip_abi_hints: @{name}: group #{g} copied to #{ng} without {', '.join(removed)}",
                      file=sys.stderr)
            else:
                lines[gi] = f"attributes #{g} = {{ {new_body} }}"
                groups[g] = (gi, new_body)
                print(f"strip_abi_hints: @{name}: removed {', '.join(removed)} from group #{g}",
                      file=sys.stderr)
        i = j
    if new_groups:
        last = max(gi for gi, _ in groups.values())
        lines[last + 1:last + 1] = new_groups
    open(dst, "w", encoding="utf-8").write("\n".join(lines))


if __name__ == "__main__":
    main()

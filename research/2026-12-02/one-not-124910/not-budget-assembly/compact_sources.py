"""Transparent source sharing for the final single-file proof.

These transformations preserve numerical data and require a subsequent Lean
compile.  They never substitute native search results for proof terms.
"""
from __future__ import annotations
import re

SEARCH = 'PEqualNP.Research.NotBudgetSoundness'


def scope_limit_options(source: str) -> str:
    """Give each declaration its module-local resource options explicitly.

    The input is comment-free Lean.  Namespace and section option scopes are
    tracked, and an existing declaration-local override takes precedence.  Only
    the four resource budgets permitted by the official reader are accepted.
    """
    allowed = {'maxRecDepth', 'maxHeartbeats', 'synthInstance.maxSize',
               'synthInstance.maxHeartbeats'}
    global_option = re.compile(r'^set_option (\S+) (\d+)\s*$')
    local_option = re.compile(r'^set_option (\S+) (\d+) in\s*$')
    declaration = re.compile(
        r'^(?:(?:private|protected) )?(?:noncomputable )?'
        r'(?:theorem|lemma|def|abbrev|structure|inductive|instance)\b')
    options = {}
    scopes = []
    out = []
    pending = []
    for line in source.splitlines(keepends=True):
        glob = global_option.fullmatch(line.rstrip('\n'))
        if glob:
            key, value = glob.groups()
            if key not in allowed:
                raise ValueError('Unsupported global resource option: '+key)
            if pending:
                raise ValueError('Global option interrupts a declaration option chain')
            options[key] = value
            continue
        local = local_option.fullmatch(line.rstrip('\n'))
        if local:
            if local[1] not in allowed:
                raise ValueError('Unsupported declaration resource option: '+local[1])
            pending.append(line)
            continue
        if not line.strip() and pending:
            pending.append(line)
            continue
        if declaration.match(line):
            overridden = {m[1] for p in pending
                          if (m := local_option.fullmatch(p.rstrip('\n')))}
            for key, value in options.items():
                if key not in overridden:
                    out.append(f'set_option {key} {value} in\n')
        elif pending:
            raise ValueError('A declaration-local option does not precede a declaration: '+line)
        out.extend(pending)
        pending = []
        out.append(line)
        if re.match(r'^(?:namespace\b|section\b|noncomputable section\b)',line):
            scopes.append(options.copy())
        elif re.match(r'^end(?:\s|$)',line):
            if scopes:
                options = scopes.pop()
    if pending:
        raise ValueError('Unterminated declaration-local option chain')
    return ''.join(out)


def mixed_parts(source: str) -> tuple[str,str]:
    theorem = source.index('\ntheorem prove_submatNI_mixed ')
    split = source.index('\ndef rootSearchRefutedN ')
    core = source[:split] + '\nend '+SEARCH+'\n'
    tail = source[:theorem] + source[split:]
    return core,tail


def thin_input_node(source: str) -> str:
    start = source.index('\ntheorem prove_submatNI ')
    end = source.index('\ntheorem prove_nodeNI ',start)
    header = source[start:end].split(' := by\n',1)[0]
    body = ''' := by
  apply prove_submatNI_mixed strongZero I hchk hL
  intro s hs
  apply Or.inr
  simpa only [Bool.not_eq_true'] using List.all_eq_true.mp hRoots s hs

'''
    return source[:start]+header+body+source[end:]


def thin_root_node(source: str) -> str:
    start = source.index('\ntheorem prove_submatNI_root_obligations ')
    end = source.index('\ndef checkRootNodeI ',start)
    header = source[start:end].split(' := by\n',1)[0]
    body = ''' := by
  apply prove_submatNI_mixed true I hchk hL
  intro s hs
  exact Or.inl (hRoots s hs)

'''
    return source[:start]+header+body+source[end:]


def compact_numeric_modules(source: str) -> tuple[str,dict]:
    metrics = {'inlined_lane_definitions':0,'shared_node_namespaces':0}
    pattern = re.compile(r'(^namespace (PEqualNP\.[A-Za-z0-9_.]+)\n)(.*?)(^end \2\s*$)',re.M|re.S)

    def rewrite(match):
        opening,ns,body,closing = match.groups()
        inputs = re.search(r'^def ((?:ni|b95)_inputs) : List Nat := [^\n]+\n',body,re.M)
        if not inputs:
            return match[0]
        iname = inputs[1]
        lanes = list(re.finditer(r'^def ((?:ni|b95)_lanes_\d+) : List \(Nat × Nat\) := (\[[^\n]*\])\n',body,re.M))
        for decl in reversed(lanes):
            name,values = decl.groups()
            if len(re.findall(r'\b'+re.escape(name)+r'\b',body)) != 2:
                continue
            use = '(lanes := '+name+')'
            if body.count(use) != 1:
                continue
            body = body[:decl.start()]+body[decl.end():]
            body = body.replace(use,'(lanes := '+values+')')
            metrics['inlined_lane_definitions'] += 1
        if len(lanes) >= 6:
            # The helper has the same proposition and computation premise as
            # prove_nodeNI; all original parameter values remain explicit.
            body = body.replace('SubRefuteNI '+iname+' ','S ')
            body = body.replace('prove_nodeNI true '+iname,'p')
            inputs = re.search(r'^def '+iname+r' : List Nat := [^\n]+\n',body,re.M)
            helper = f'''
abbrev S := SubRefuteNI {iname}
theorem p {{M K B : Nat}} {{lanes : List (Nat × Nat)}}
    (hL : ∀ q ∈ lanes, S q.1 (q.2 - 1) B)
    (h : runNodeNI true {iname} M K B lanes = true) : S M K B :=
  prove_nodeNI true {iname} hL h

'''
            body = body[:inputs.end()]+helper+body[inputs.end():]
            metrics['shared_node_namespaces'] += 1
        return opening+body+closing

    return pattern.sub(rewrite,source),metrics


def short_names(body: str, target: str) -> str:
    return body.replace(target+'.','')


def merge_chunk_scopes(body: str, namespaces: list[str]) -> str:
    for ns in namespaces:
        pattern = r'\nend '+re.escape(ns)+r'\n\s*namespace '+re.escape(ns)+r'\nopen Base\nopen Compute\nopen Search\n'
        body = re.sub(pattern,'\n',body)
    return body

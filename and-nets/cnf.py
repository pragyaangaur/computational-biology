"""Deterministic CNF for the exact minimum-dimension decision problem.

The optional minimality constraints are justified for the least counterexample.
Every global simple directed cycle of odd sign must have conflicting off-cycle
literal requirements, which is equivalent to absence of a local negative cycle.
"""
import argparse
import itertools
import json
from pathlib import Path


class CNF:
    def __init__(self):
        self.variables = 0
        self.clauses = []
        self.gates = {}
        self.true = self.var()
        self.clauses.append((self.true,))

    def var(self):
        self.variables += 1
        return self.variables

    def add(self, *lits):
        literals = set(lits)
        if self.true in literals or any(-v in literals for v in literals):
            return
        literals.discard(-self.true)
        self.clauses.append(tuple(sorted(literals)))

    def either(self, values):
        s = set(values)
        if self.true in s or any(-v in s for v in s):
            return self.true
        s.discard(-self.true)
        if not s:
            return -self.true
        if len(s) == 1:
            return next(iter(s))
        key = tuple(sorted(s))
        if key in self.gates:
            return self.gates[key]
        v = self.var()
        self.gates[key] = v
        for x in key:
            self.add(-x, v)
        self.add(-v, *key)
        return v

    def both(self, values):
        return -self.either(-v for v in values)

    def xor(self, a, b):
        return self.either((self.both((a, -b)), self.both((-a, b))))

    def odd(self, values):
        out = -self.true
        for v in values:
            out = self.xor(out, v)
        return out

    def unary_count(self, values):
        previous = []
        for v in values:
            current = []
            for k in range(len(previous)+1):
                # At least k+1 true: already k+1, or k and the new bit.
                a = previous[k] if k < len(previous) else -self.true
                b = previous[k-1] if k else self.true
                current.append(self.either((a, self.both((b,v)))))
            previous = current
        return previous

    def write(self, path):
        with path.open('w') as f:
            f.write(f'p cnf {self.variables} {len(self.clauses)}\n')
            for c in self.clauses:
                f.write(' '.join(map(str, c)) + ' 0\n')


def cycles(n, max_cycle=None):
    for length in range(2,min(n,max_cycle or n)+1):
        for vertices in itertools.combinations(range(n),length):
            for rest in itertools.permutations(vertices[1:]):
                yield (vertices[0],*rest)


def structured_cycles(n, base, max_cycle=None, signed=False):
    limit=min(n,max_cycle or n)
    def visit(path):
        start, last = path[0], path[-1]
        if len(path)>1 and (start<base or last<start) and (signed or sum(i<base for i in path)%2):
            yield tuple(path)
        if len(path)==limit:
            return
        for target in range(start+1,n):
            if target not in path and (target<base or last<target):
                yield from visit(path+[target])
    for start in range(base):
        yield from visit([start])


def build(n, minimal=True, faces=0, enhanced=False, max_cycle=None, copies=None, reduce=False, anchor=None, near=None, distance=0, local_rank=False, base=None, anchor_sign=None, signature=False, feedback=None, bad_anchor=False, switch_unary=False, shortest_anchor=False, context_reduce=False, positive_closure=False, positive_order=False, collapsed=False, ancestor_order=False, positive_roots=None, positive_classes=None, symbolic_faces=False, face_closure=False, anchored_collapsed=False, face_rank=False, multi_zero_closure=False, all_zero_faces=False, descendant_closure=False, zero_face_order=False, collapsed_zero_faces=False, anchor_external_order=False, anchor_external_degree=None, anchor_faces=False, anchor_complement_faces=False, triangle_min_degree=False, anchor_external_inputs=None, external_lex_leader=False, refinement_cycles=None, refinement_states=None, internal_cycles=False, positive_root_count=None):
    cnf = CNF()
    p = [[cnf.var() for _ in range(n)] for _ in range(n)]
    m = [[cnf.var() for _ in range(n)] for _ in range(n)]
    selected = [cnf.var() for i in range(n)] if copies is not None else []
    if selected and copies < n:
        cnf.add(-cnf.unary_count(selected)[copies])
    edge = [[cnf.either((p[i][j],m[i][j])) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            cnf.add(-p[i][j],-m[i][j])
        cnf.add(-m[i][i])
        if minimal:
            cnf.add(-p[i][i])
            cnf.add(*edge[i])
    mismatches = []
    outputs = []
    split = base if base is not None else feedback
    if split is not None:
        assert 1 < split < n and not faces and not local_rank
        for i in range(n):
            for j in range(n):
                if i < split:
                    if base is not None: cnf.add(-p[i][j])
                else:
                    if base is not None: cnf.add(-m[i][j])
                    if j >= i:
                        cnf.add(-p[i][j]);cnf.add(-m[i][j])
        for x in range(1 << split):
            vals = [cnf.true if x & (1<<j) else -cnf.true for j in range(split)]
            for i in range(split,n):
                factors = [cnf.either((-p[i][j],vals[j])) for j in range(i)]
                if feedback is not None: factors += [cnf.either((-m[i][j],-vals[j])) for j in range(i)]
                vals.append(cnf.both(factors))
            match=[]
            for i in range(split):
                factors = [cnf.either((-m[i][j],-vals[j])) for j in range(n)]
                if feedback is not None: factors += [cnf.either((-p[i][j],vals[j])) for j in range(n)]
                match.append(cnf.both(factors))
            cnf.add(*(-match[i] if x & (1<<i) else match[i] for i in range(split)))
    else:
        for x in range(1 << n):
            mismatch = []
            output = []
            for i in range(n):
                match = cnf.both(-m[i][j] if x & (1<<j) else -p[i][j] for j in range(n))
                output.append(match)
                mismatch.append(-match if x & (1<<i) else match)
            cnf.add(*mismatch)
            mismatches.append(mismatch)
            outputs.append(output)
    if collapsed:
        assert positive_order
        # Expand the positive dependencies in topological order. Fixed points
        # of the resulting negative-only network are exactly the original ones.
        inherited = []
        for i in range(n):
            row = [cnf.either([m[i][j]] + [cnf.both((p[i][k], inherited[k][j]))
                                         for k in range(i)]) for j in range(n)]
            inherited.append(row)
            cnf.add(-row[i])
        for x in range(1 << n):
            match = [cnf.both(-inherited[i][j] for j in range(n) if x & (1 << j))
                     for i in range(n)]
            cnf.add(*(-match[i] if x & (1 << i) else match[i] for i in range(n)))
    zero_face_states = {}
    single_face_states = []
    multi_zero_states = []
    zero_descendant_states = []
    collapsed_zero_states = []
    if collapsed_zero_faces:
        assert anchored_collapsed and symbolic_faces and faces
    if descendant_closure or zero_face_order:
        assert symbolic_faces and positive_closure and faces
    if multi_zero_closure:
        assert symbolic_faces and positive_closure and faces >= 2
    if face_rank:
        assert symbolic_faces and faces and copies is None
    if face_closure:
        assert symbolic_faces and positive_closure and faces
    if anchor_faces or anchor_complement_faces:
        assert anchor is not None and symbolic_faces and faces > 0
    if all_zero_faces:
        assert symbolic_faces and faces > 0
    if faces:
        assert minimal
        extra_faces = [fixed for fixed in (tuple(range(anchor[0],n)), tuple(range(anchor[0]+1,n))) if fixed] if anchor_complement_faces else []
        largest = n if all_zero_faces else max([faces, anchor[0]+1 if anchor_faces else 0] + [len(fixed) for fixed in extra_faces])
        for k in range(1,largest+1):
            if k<=faces or all_zero_faces:
                candidates = range(n)
            elif anchor_faces:
                candidates = range(anchor[0]+1)
            else:
                candidates = ()
            fixed_sets = list(itertools.combinations(candidates,k))
            fixed_sets.extend(fixed for fixed in extra_faces if len(fixed)==k and fixed not in fixed_sets)
            for fixed in fixed_sets:
                free = [i for i in range(n) if i not in fixed]
                all_values = k<=faces or (anchor_faces and all(i<=anchor[0] for i in fixed)) or fixed in extra_faces
                values_to_test = itertools.product((0,1),repeat=k) if all_values else [(0,)*k]
                for values in values_to_test:
                    if symbolic_faces:
                        values_by_vertex = dict(zip(fixed,values))
                        state = [cnf.var() if i in free else (cnf.true if values_by_vertex[i] else -cnf.true)
                                 for i in range(n)]
                        if face_rank and k==1:
                            single_face_states.append(state)
                        if face_closure and k==1 and values==(0,):
                            zero_face_states[fixed[0]]=state
                        matches = [cnf.both([cnf.either((-p[i][j],state[j])) for j in range(n)] +
                                            [cnf.either((-m[i][j],-state[j])) for j in range(n)])
                                   for i in range(n)]
                        if collapsed_zero_faces and not any(values):
                            collapsed_zero_states.append((fixed,state,matches))
                        if (descendant_closure or zero_face_order) and not any(values):
                            zero_descendant_states.append((fixed,state))
                        if multi_zero_closure and k>1 and not any(values):
                            multi_zero_states.append((fixed,state,matches))
                        for i in free:
                            cnf.add(-state[i],matches[i])
                            cnf.add(state[i],-matches[i])
                        cnf.add(*(cnf.xor(state[i],matches[i]) for i in fixed))
                    else:
                        face_base = sum(v<<i for i,v in zip(fixed,values))
                        states = [face_base+sum(v<<i for i,v in zip(free,remaining)) for remaining in itertools.product((0,1),repeat=len(free))]
                        cnf.add(*(cnf.both(-mismatches[x][i] for i in free) for x in states))
    if minimal:
        # Every nonempty proper set has an outgoing edge (strong connectivity).
        for x in range(1,(1<<n)-1):
            cnf.add(*(edge[i][j] for j in range(n) if x & (1<<j)
                      for i in range(n) if not x & (1<<i)))
    if reduce:
        assert minimal and copies is None
        for j in range(n):
            cnf.add(*(m[i][j] for i in range(n)))
            atleast_two = cnf.unary_count(edge[j])[1]
            cnf.add(atleast_two,*(p[i][j] for i in range(n)))
    if positive_order:
        assert minimal and anchor is None and near is None and split is None
        for i in range(n):
            for j in range(i,n):
                cnf.add(-p[i][j])
    if positive_classes is not None:
        assert positive_order and not ancestor_order and positive_roots is None
        assert all(size > 0 for size in positive_classes) and sum(positive_classes) == n
        groups = [g for g,size in enumerate(positive_classes) for _ in range(size)]
        for i in range(n):
            for j in range(n):
                if groups[i] != groups[j]:
                    cnf.add(-p[i][j])
            if i != groups.index(groups[i]):
                cnf.add(*(p[i][j] for j in range(i) if groups[i] == groups[j]))
    if positive_roots is not None:
        assert positive_order and 0 < positive_roots <= n
        for i in range(n):
            if i < positive_roots:
                for j in range(n):
                    cnf.add(-p[i][j])
            else:
                cnf.add(*p[i])
    if positive_root_count is not None:
        assert minimal and 0 <= positive_root_count <= n
        roots = cnf.unary_count([-cnf.either(row) for row in p])
        if positive_root_count:
            cnf.add(roots[positive_root_count-1])
        if positive_root_count < n:
            cnf.add(-roots[positive_root_count])
    if ancestor_order:
        assert positive_order and positive_closure
    if anchored_collapsed:
        assert positive_closure and not collapsed
    if positive_closure:
        assert minimal
        # A transitive superset of positive reachability must be irreflexive.
        ancestor = [[cnf.var() for _ in range(n)] for _ in range(n)]
        for i in range(n):
            cnf.add(-ancestor[i][i])
            for j in range(n):
                cnf.add(-p[i][j], ancestor[i][j])
                for k in range(n):
                    cnf.add(-ancestor[i][j], -ancestor[j][k], ancestor[i][k])
        if anchored_collapsed:
            # The actual positive ancestor relation makes these expanded rows
            # equivalent at fixed points, including in an anchored labeling.
            inherited = [[cnf.either([m[i][j]] +
                                     [cnf.both((ancestor[i][k], m[k][j])) for k in range(n)])
                          for j in range(n)] for i in range(n)]
            for i in range(n):
                cnf.add(-inherited[i][i])
            for fixed,state,matches in collapsed_zero_states:
                for i in range(n):
                    factors = [-ancestor[i][j] for j in fixed if j != i]
                    factors += [cnf.either((-inherited[i][j],-state[j])) for j in range(n)]
                    expanded = cnf.both(factors)
                    cnf.add(-matches[i],expanded)
                    cnf.add(matches[i],-expanded)
            for x in range(1 << n):
                match = [cnf.both(-inherited[i][j] for j in range(n) if x & (1 << j))
                         for i in range(n)]
                cnf.add(*(-match[i] if x & (1 << i) else match[i] for i in range(n)))
        for i,state in zero_face_states.items():
            for j in range(n):
                if i!=j:
                    cnf.add(-ancestor[i][j],state[j])
        for fixed,state,matches in multi_zero_states:
            for i in fixed:
                for j in range(n):
                    if i != j:
                        cnf.add(-matches[i],-ancestor[i][j],state[j])
        for fixed,state in zero_descendant_states:
            if descendant_closure:
                for i in fixed:
                    for j in range(n):
                        if i != j:
                            cnf.add(-ancestor[j][i],-state[j])
            if zero_face_order:
                for i in range(n):
                    for j in range(n):
                        if i != j:
                            cnf.add(-ancestor[i][j],-state[i],state[j])
        if ancestor_order:
            counts = [cnf.unary_count(row) for row in ancestor]
            negative_counts = [cnf.unary_count(row) for row in m]
            for i in range(n-1):
                for a,b in zip(counts[i], counts[i+1]):
                    cnf.add(-a,b)
                equal = cnf.both(-cnf.xor(a,b) for a,b in zip(counts[i],counts[i+1]))
                for a,b in zip(negative_counts[i],negative_counts[i+1]):
                    cnf.add(-equal,-a,b)
        for i in range(n):
            # Every vertex and all of its positive ancestors can be true together.
            closure = [cnf.true if i == j else ancestor[i][j] for j in range(n)]
            for j in range(n):
                for k in range(n):
                    cnf.add(-closure[j], -closure[k], -m[j][k])
    if context_reduce:
        assert minimal
        for v in range(n):
            targets=[]
            for i in range(n):
                if i==v:continue
                compatible=cnf.both(-cnf.either((cnf.both((p[v][j],m[i][j])),cnf.both((m[v][j],p[i][j])))) for j in range(n))
                missing=[cnf.both((edge[v][j],-edge[i][j])) for j in range(n)]
                at_least_two=cnf.unary_count(missing)[1]
                targets.append(cnf.both((m[i][v],compatible,at_least_two)))
            cnf.add(*(p[i][v] for i in range(n)),*targets)
    if switch_unary:
        assert minimal
        for i in range(n):
            at_least_two=cnf.unary_count(edge[i])[1]
            for j in range(n):cnf.add(-m[i][j],at_least_two)
    if near is not None:
        assert len(near)<=n
        changes=[]
        for i,row in enumerate(near):
            for j in range(len(near)):
                if j in row["positive"]:changes.append(-p[i][j])
                elif j in row["negative"]:changes.append(-m[i][j])
                else:changes.append(edge[i][j])
        cnf.add(-cnf.unary_count(changes)[distance])
    if anchor:
        k,d = anchor
        assert 2 <= k < n and 1 <= d < k
        cnf.add(p[0][k]); cnf.add(m[d][k])
        for j in range(k):
            successor=(j+1)%k
            cnf.add(edge[successor][j])
            other=[i for i in range(k) if i!=successor]
            cnf.add(-cnf.either(p[i][j] for i in other),-cnf.either(m[i][j] for i in other))
        cnf.add(cnf.odd(m[(j+1)%k][j] for j in range(k)))
        if anchor_sign is not None:
            assert anchor_sign.bit_count()%2 == 1 and 0 <= anchor_sign < (1<<k)
            for j in range(k):
                cnf.add(m[(j+1)%k][j] if anchor_sign & (1<<j) else -m[(j+1)%k][j])
        if bad_anchor:
            assert reduce
            chordfree=[cnf.both(-m[t][j] for t in range(k) if t!=j and t!=(j+1)%k) for j in range(k)]
            bad=[]
            for start in range(k):
                # The subdivided, reversed cycle has a bad original vertex.
                parity=-cnf.true
                constraints=[chordfree[start]]
                w=start
                for _ in range(k-1):
                    prev=(w-1)%k
                    parity=cnf.xor(parity,m[w][prev])
                    w=prev
                    constraints.append(cnf.either((-parity,chordfree[w])))
                bad.append(cnf.both(constraints))
                # Or its bad vertex is a subdivision of a positive cycle edge.
                prev=(start-1)%k
                parity=cnf.true
                constraints=[p[start][prev],chordfree[prev]]
                w=prev
                for _ in range(k-1):
                    prev=(w-1)%k
                    parity=cnf.xor(parity,m[w][prev])
                    w=prev
                    constraints.append(cnf.either((-parity,chordfree[w])))
                bad.append(cnf.both(constraints))
            cnf.add(cnf.either(bad))
    if triangle_min_degree:
        assert anchor is not None and anchor[0] == 3 and minimal and positive_closure
        _,d = anchor
        counts = [cnf.unary_count(row) for row in edge]
        for a in range(n):
            if a == 0:
                continue
            options = []
            for b in range(n):
                if b == a:
                    continue
                for c in range(n):
                    if c in (a,b):
                        continue
                    target = b if d == 1 else c
                    external = cnf.either(cnf.both((p[a][j],m[target][j]))
                                          for j in range(n) if j not in (a,b,c))
                    options.append(cnf.both((m[b][a],m[c][b],m[a][c],external)))
            eligible = cnf.either(options)
            for first,other in zip(counts[0],counts[a]):
                cnf.add(-eligible,-first,other)
    if anchor_external_degree is not None:
        assert anchor is not None and minimal and anchor_external_degree in ("unary", "multiple", "two", "three-plus", "three", "four-plus")
        counts = cnf.unary_count(edge[anchor[0]])
        if anchor_external_degree == "unary":
            cnf.add(-counts[1])
        else:
            cnf.add(counts[1])
            if anchor_external_degree == "two":
                cnf.add(-counts[2])
            elif anchor_external_degree in ("three-plus", "three", "four-plus"):
                cnf.add(counts[2])
                if anchor_external_degree == "three":
                    cnf.add(-counts[3])
                elif anchor_external_degree == "four-plus":
                    cnf.add(counts[3])
    if anchor_external_inputs is not None:
        assert anchor is not None and anchor_external_inputs in ("negative-only", "has-positive")
        has_positive = cnf.either(p[anchor[0]])
        cnf.add(has_positive if anchor_external_inputs == "has-positive" else -has_positive)
    if anchor_external_order:
        assert anchor is not None
        k,d = anchor
        for v in range(k+1,n):
            candidate = cnf.both((p[0][v],m[d][v]))
            prefix = candidate
            for j in range(k):
                a_bits = (p[k][j],m[k][j],p[j][k],m[j][k])
                b_bits = (p[v][j],m[v][j],p[j][v],m[j][v])
                for a,b in zip(a_bits,b_bits):
                    cnf.add(-prefix,-a,b)
                    prefix = cnf.both((prefix,-cnf.xor(a,b)))
    # Simultaneous relabeling permits sorting by numbers of positive and negative inputs.
    pc = [cnf.unary_count(r) for r in p]
    mc = [cnf.unary_count(r) for r in m]
    sort_start=n if near is not None or split is not None or positive_order else (anchor[0]+1 if anchor else 0)
    for i in range(sort_start,n-1):
        prefix = cnf.true
        if signature:
            assert anchor is not None
            k=anchor[0]
            for j in range(k+1):
                a_bits=(p[i][j],m[i][j],p[j][i],m[j][i])
                b_bits=(p[i+1][j],m[i+1][j],p[j][i+1],m[j][i+1])
                for a,b in zip(a_bits,b_bits):
                    cnf.add(-prefix,-a,b)
                    prefix=cnf.both((prefix,-cnf.xor(a,b)))
        for a,b in zip(pc[i],pc[i+1]):
            cnf.add(-prefix,-a,b)
        eq = cnf.both([prefix]+[-cnf.xor(a,b) for a,b in zip(pc[i],pc[i+1])])
        for a,b in zip(mc[i],mc[i+1]):
            cnf.add(-eq,-a,b)
    if external_lex_leader:
        assert anchor is not None and signature
        k = anchor[0]
        for a,b in itertools.combinations(range(k+1,n),2):
            equalities = [-cnf.xor(x,y) for x,y in zip(pc[a]+mc[a],pc[b]+mc[b])]
            for j in range(k+1):
                a_bits = (p[a][j],m[a][j],p[j][a],m[j][a])
                b_bits = (p[b][j],m[b][j],p[j][b],m[j][b])
                equalities.extend(-cnf.xor(x,y) for x,y in zip(a_bits,b_bits))
            prefix = cnf.both(equalities)
            rename = list(range(n))
            rename[a],rename[b] = b,a
            for i in range(n):
                for j in range(n):
                    for matrix in (p,m):
                        original = matrix[i][j]
                        swapped = matrix[rename[i]][rename[j]]
                        if original != swapped:
                            cnf.add(-prefix,-original,swapped)
                            prefix = cnf.both((prefix,-cnf.xor(original,swapped)))
    if enhanced and not signature:
        for i in range(max(1,sort_start),n-1):
            eq = cnf.both(-cnf.xor(a,b) for a,b in zip(pc[i]+mc[i],pc[i+1]+mc[i+1]))
            cnf.add(-eq,-m[0][i],m[0][i+1])
            cnf.add(-eq,-p[0][i],edge[0][i+1])
    if face_rank:
        width = (n-1).bit_length()
        for state in single_face_states:
            ranks = [[cnf.var() for _ in range(width)] for _ in range(n)]
            color = [cnf.var() for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    factors = [edge[i][j]]
                    for k in range(n):
                        if k != j:
                            factors.extend((cnf.either((-p[i][k], state[k])),
                                            cnf.either((-m[i][k], -state[k]))))
                    active = cnf.both(factors)
                    same = cnf.true
                    le = cnf.true
                    for a,b in zip(ranks[j], ranks[i]):
                        eq = -cnf.xor(a,b)
                        same = cnf.both((same,eq))
                        le = cnf.either((cnf.both((-a,b)),cnf.both((eq,le))))
                    cnf.add(-active,le)
                    odd = cnf.xor(color[i],color[j])
                    cnf.add(-active,-same,-m[i][j],odd)
                    cnf.add(-active,-same,-p[i][j],-odd)
    if local_rank or refinement_states:
        assert copies is None and split is None
        width=(n-1).bit_length()
        ranked_states = range(1 << n) if local_rank else sorted(set(refinement_states))
        for x in ranked_states:
            assert 0 <= x < 1 << n
            ranks=[[cnf.var() for _ in range(width)] for _ in range(n)]
            color=[cnf.var() for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    if i==j:continue
                    active=cnf.xor(outputs[x][i],outputs[x^(1<<j)][i])
                    same=cnf.true
                    le=cnf.true
                    for a,b in zip(ranks[j],ranks[i]):
                        eq=-cnf.xor(a,b)
                        same=cnf.both((same,eq))
                        le=cnf.either((cnf.both((-a,b)),cnf.both((eq,le))))
                    cnf.add(-active,le)
                    odd=cnf.xor(color[i],color[j])
                    cnf.add(-active,-same,-m[i][j],odd)
                    cnf.add(-active,-same,-p[i][j],-odd)
    cycle_list = structured_cycles(n,split,max_cycle,feedback is not None) if split is not None else cycles(n,1 if local_rank else max_cycle)
    if refinement_cycles:
        assert split is None
        additional = sorted({tuple(cycle) for cycle in refinement_cycles})
        assert all(2 <= len(cycle) <= n and len(set(cycle)) == len(cycle) and
                   all(0 <= j < n for j in cycle) for cycle in additional)
        cycle_list = itertools.chain(cycle_list, additional)
    for c in cycle_list:
        pred = {c[(k+1)%len(c)]:v for k,v in enumerate(c)}
        existing = [edge[i][j] for i,j in pred.items()]
        odd = cnf.true if base is not None else cnf.odd(m[i][j] for i,j in pred.items())
        conflicts = []
        sources = c if internal_cycles or (shortest_anchor and len(c)<anchor[0]) else range(n)
        for j in sources:
            other = [i for i in c if pred[i]!=j]
            if len(other)>1:
                positive = cnf.either(p[i][j] for i in other)
                negative = cnf.either(m[i][j] for i in other)
                conflicts.append(cnf.both((positive,negative)))
        if selected:
            for i,j in pred.items():
                for k in c:
                    if k != i:
                        opposite = cnf.either((cnf.both((p[i][j],m[k][j])),cnf.both((m[i][j],p[k][j]))))
                        conflicts.append(cnf.both((selected[j],opposite)))
        cnf.add(*(-v for v in existing),-odd,*conflicts)
    return cnf


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('n',type=int)
    parser.add_argument('output',type=Path)
    parser.add_argument('--general',action='store_true')
    parser.add_argument('--faces',type=int,default=0)
    parser.add_argument('--enhanced',action='store_true')
    parser.add_argument('--max-cycle',type=int)
    parser.add_argument('--copies',type=int)
    parser.add_argument('--reduce',action='store_true')
    parser.add_argument('--anchor',nargs=2,type=int)
    parser.add_argument('--near',type=Path)
    parser.add_argument('--distance',type=int,default=4)
    parser.add_argument('--local-rank',action='store_true')
    parser.add_argument('--base',type=int)
    parser.add_argument('--anchor-sign',type=int)
    parser.add_argument('--signature',action='store_true')
    parser.add_argument('--feedback',type=int)
    parser.add_argument('--bad-anchor',action='store_true')
    parser.add_argument('--switch-unary',action='store_true')
    parser.add_argument('--shortest-anchor',action='store_true')
    parser.add_argument('--context-reduce',action='store_true')
    parser.add_argument('--positive-closure',action='store_true')
    parser.add_argument('--positive-order',action='store_true')
    parser.add_argument('--collapsed',action='store_true')
    parser.add_argument('--ancestor-order',action='store_true')
    parser.add_argument('--positive-roots',type=int)
    parser.add_argument('--positive-root-count',type=int)
    parser.add_argument('--positive-classes',type=int,nargs='+')
    parser.add_argument('--symbolic-faces',action='store_true')
    parser.add_argument('--face-closure',action='store_true')
    parser.add_argument('--anchored-collapsed',action='store_true')
    parser.add_argument('--face-rank',action='store_true')
    parser.add_argument('--multi-zero-closure',action='store_true')
    parser.add_argument('--all-zero-faces',action='store_true')
    parser.add_argument('--descendant-closure',action='store_true')
    parser.add_argument('--zero-face-order',action='store_true')
    parser.add_argument('--collapsed-zero-faces',action='store_true')
    parser.add_argument('--anchor-external-order',action='store_true')
    parser.add_argument('--anchor-external-degree',choices=['unary','multiple','two','three-plus','three','four-plus'])
    parser.add_argument('--anchor-faces',action='store_true')
    parser.add_argument('--anchor-complement-faces',action='store_true')
    parser.add_argument('--triangle-min-degree',action='store_true')
    parser.add_argument('--anchor-external-inputs',choices=['negative-only','has-positive'])
    parser.add_argument('--external-lex-leader',action='store_true')
    parser.add_argument('--refinement-trace',type=Path)
    parser.add_argument('--internal-cycles',action='store_true')
    args=parser.parse_args()
    refinement = json.loads(args.refinement_trace.read_text()) if args.refinement_trace else {}

    cnf=build(args.n,not args.general,args.faces,args.enhanced,args.max_cycle,args.copies,args.reduce,args.anchor,json.loads(args.near.read_text())['rows'] if args.near else None,args.distance,args.local_rank,args.base,args.anchor_sign,args.signature,args.feedback,args.bad_anchor,args.switch_unary,args.shortest_anchor,args.context_reduce,args.positive_closure,args.positive_order,args.collapsed,args.ancestor_order,args.positive_roots,args.positive_classes,args.symbolic_faces,args.face_closure,args.anchored_collapsed,args.face_rank,args.multi_zero_closure,args.all_zero_faces,args.descendant_closure,args.zero_face_order,args.collapsed_zero_faces,args.anchor_external_order,args.anchor_external_degree,args.anchor_faces,args.anchor_complement_faces,args.triangle_min_degree,args.anchor_external_inputs,args.external_lex_leader,refinement.get('cycles'),refinement.get('states'),args.internal_cycles,args.positive_root_count)
    cnf.write(args.output)
    print(f'{args.n}: {cnf.variables} variables, {len(cnf.clauses)} clauses')

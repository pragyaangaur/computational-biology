"""Reconstruct the exact anchored CNF from a checked certificate record."""
from cnf import build


def build_record(record):
    n, k, d = record['dimension'], record['length'], record['distance']
    refinement = record.get('refinement', {})
    return build(n,True,record.get('faces',1),True,max_cycle=record.get('max_cycle'),
                  reduce=record.get('reduce',True),anchor=(k,d),anchor_sign=record.get('anchor_sign'),signature=record.get('signature',False),
                  bad_anchor=record.get('bad_anchor',False),switch_unary=record.get('switch_unary',False),
                  shortest_anchor=record.get('shortest_anchor',False),
                  positive_closure=record.get('positive_closure',False),
                  context_reduce=record.get('context_reduce',False),
                  symbolic_faces=record.get('symbolic_faces',False),
                  face_closure=record.get('face_closure',False),
                  anchored_collapsed=record.get('anchored_collapsed',False),
                  face_rank=record.get('face_rank',False),
                  multi_zero_closure=record.get('multi_zero_closure',False),
                  all_zero_faces=record.get('all_zero_faces',False),
                  descendant_closure=record.get('descendant_closure',False),
                  zero_face_order=record.get('zero_face_order',False),
                  collapsed_zero_faces=record.get('collapsed_zero_faces',False),
                  anchor_external_order=record.get('anchor_external_order',False),
                  anchor_external_degree=record.get('anchor_external_degree'),
                  anchor_faces=record.get('anchor_faces',False),
                  anchor_complement_faces=record.get('anchor_complement_faces',False),
                  triangle_min_degree=record.get('triangle_min_degree',False),
                  anchor_external_inputs=record.get('anchor_external_inputs'),
                  external_lex_leader=record.get('external_lex_leader',False),
                  refinement_cycles=refinement.get('cycles'), refinement_states=refinement.get('states'),positive_root_count=record.get('positive_root_count'))

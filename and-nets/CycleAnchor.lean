module

public import CycleEncoding
public import NetworkEncoding
public import FiniteReduction

@[expose] public section

namespace AndNet

theorem walkEdges_append (left right : List V) (final : V) :
    walkEdges (left ++ right) final = walkEdges left (right.headD final) ++ walkEdges right final := by
  induction left with
  | nil => rfl
  | cons a rest ih =>
    change (a, (rest ++ right).headD final) :: walkEdges (rest ++ right) final =
      (a, rest.headD (right.headD final)) :: (walkEdges rest (right.headD final) ++ walkEdges right final)
    rw [ih]
    cases rest <;> rfl

theorem walkEdges_target (vertices : List V) (final a b : V)
    (member : (a,b) ∈ walkEdges vertices final) : b ∈ vertices ∨ b = final := by
  induction vertices with
  | nil => simp [walkEdges] at member
  | cons h rest ih =>
    rcases List.mem_cons.mp member with eq | later
    · cases eq
      cases rest with
      | nil => exact Or.inr rfl
      | cons j tail => exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact (ih later).imp (List.mem_cons_of_mem _) id

/-- A conflict external to a closed walk gives signed arcs from its source
    to two distinct cycle targets. -/
theorem external_conflict_targets (G : Network V) (u : V) (vertices : List V)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (closed : vertices.headD u = u) (nonempty : vertices ≠ [])
    (source : V) (conflict : cycleConflict G vertices u source) :
    ∃ positiveTarget negativeTarget, positiveTarget ∈ vertices ∧ negativeTarget ∈ vertices ∧
      positiveTarget ≠ negativeTarget ∧ G.positive source positiveTarget ∧ G.negative source negativeTarget := by
  obtain ⟨⟨a,p,member,_,positive⟩,⟨b,q,member',_,negative⟩⟩ := conflict
  have uMember : u ∈ vertices := by
    cases vertices with
    | nil => contradiction
    | cons head tail =>
      have eq : head = u := closed
      subst head
      exact List.mem_cons_self ..
  have targetMember (j i : V) (edge : (j,i) ∈ walkEdges vertices u) : i ∈ vertices := by
    rcases walkEdges_target vertices u j i edge with present | eq
    · exact present
    · simpa [eq] using uMember
  refine ⟨p,q,targetMember a p member,targetMember b q member',?_,positive,negative⟩
  intro eq
  subst q
  exact disjoint source p positive negative

/-- Rotating the source list around a chosen cycle vertex preserves its
    directed edge multiset. -/
theorem rotate_cycle_edges (prefixPath suffixPath : List V) (start u : V)
    (closed : (prefixPath ++ start :: suffixPath).headD u = u) :
    (walkEdges ((start :: suffixPath) ++ prefixPath) start).Perm
      (walkEdges (prefixPath ++ start :: suffixPath) u) := by
  have head : prefixPath.headD start = u := by
    cases prefixPath <;> simpa using closed
  rw [walkEdges_append, walkEdges_append, head]
  simp only [List.headD_cons]
  exact List.perm_append_comm

/-- The negative sign parity of a signed walk agrees with the negative-input
    parity expression whenever the signed input sets are disjoint. -/
theorem marked_walk_parity (G : Network V) {u v : V} {vertices : List V} {parity : Bool}
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (walk : MarkedWalk G.positive G.negative u v vertices parity) :
    pathParity (assignmentOfNetwork G) vertices v = parity := by
  classical
  induction walk with
  | nil u => rfl
  | @pos a b c rest parity edge tail ih =>
    simp only [pathParity, walkEdges, List.foldr_cons, ← tail.start_eq_head]
    have absent : assignmentOfNetwork G (.neg a b) = false := by simp [assignmentOfNetwork, disjoint a b edge]
    rw [absent]
    simpa [pathParity] using ih
  | @neg a b c rest parity edge tail ih =>
    simp only [pathParity, walkEdges, List.foldr_cons, ← tail.start_eq_head]
    have present : assignmentOfNetwork G (.neg a b) = true := by simp [assignmentOfNetwork, edge]
    rw [present]
    simp only [Bool.true_xor]
    exact congrArg Bool.not ih

/-- XOR parity is invariant under a permutation of its list of inputs. -/
theorem fold_xor_perm (f : A → Bool) {left right : List A} (perm : left.Perm right) :
    left.foldr (fun a parity => f a ^^ parity) false = right.foldr (fun a parity => f a ^^ parity) false := by
  induction perm with
  | nil => rfl
  | cons a perm ih => simp [ih]
  | swap a b rest =>
    simp only [List.foldr_cons]
    cases f a <;> cases f b <;> simp
  | trans p q ihP ihQ => exact ihP.trans ihQ

/-- Rotate a global signed simple cycle to any one of its vertices. Its sign
    and distinct-source property are preserved. -/
theorem rotate_global_cycle (G : Network V) (u start : V) (prefixPath suffixPath : List V)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (distinct : (prefixPath ++ start :: suffixPath).Nodup)
    (cycle : MarkedWalk G.positive G.negative u u (prefixPath ++ start :: suffixPath) true) :
    (((start :: suffixPath) ++ prefixPath).Nodup) ∧
      MarkedWalk G.positive G.negative start start ((start :: suffixPath) ++ prefixPath) true := by
  classical
  have closed := cycle.start_eq_head.symm
  have edgePerm := rotate_cycle_edges prefixPath suffixPath start u (by simpa using closed)
  let rotated := (start :: suffixPath) ++ prefixPath
  have present : ∀ a b, (a,b) ∈ walkEdges rotated start →
      (networkOfAssignment (assignmentOfNetwork G)).positive a b ∨
        (networkOfAssignment (assignmentOfNetwork G)).negative a b := by
    rw [assignment_network_inverse]
    intro a b member
    exact cycle.edges_present a b (edgePerm.mem_iff.mp member)
  have rotatedWalk := marked_walk_of_present (assignmentOfNetwork G) rotated start present
  have parity := fold_xor_perm (fun edge => assignmentOfNetwork G (.neg edge.1 edge.2)) edgePerm
  change pathParity (assignmentOfNetwork G) rotated start =
    pathParity (assignmentOfNetwork G) (prefixPath ++ start :: suffixPath) u at parity
  rw [marked_walk_parity G disjoint cycle] at parity
  rw [assignment_network_inverse, parity] at rotatedWalk
  refine ⟨?_, ?_⟩
  · exact List.perm_append_comm.nodup_iff.mpr distinct
  · simpa [rotated] using rotatedWalk

/-- Locate a chosen vertex in a list as a prefix and suffix. -/
theorem split_list_at_member (a : V) (vertices : List V) (member : a ∈ vertices) :
    ∃ left right, vertices = left ++ a :: right := by
  induction vertices with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with eq | later
    · subst head
      exact ⟨[], tail, rfl⟩
    · obtain ⟨left,right,eq⟩ := ih later
      exact ⟨head :: left, right, by simp [eq]⟩

/-- Conflict requirements depend only on the set of cycle edges. -/
theorem cycle_conflict_perm (G : Network V) (vertices others : List V) (u v source : V)
    (perm : (walkEdges vertices u).Perm (walkEdges others v)) :
    cycleConflict G vertices u source ↔ cycleConflict G others v source := by
  simp only [cycleConflict, requiredPositive, requiredNegative]
  constructor
  · rintro ⟨⟨a,b,first,notFirst,positive⟩, ⟨c,d,second,notSecond,negative⟩⟩
    exact ⟨⟨a,b,perm.mem_iff.mp first,notFirst,positive⟩,
      ⟨c,d,perm.mem_iff.mp second,notSecond,negative⟩⟩
  · rintro ⟨⟨a,b,first,notFirst,positive⟩, ⟨c,d,second,notSecond,negative⟩⟩
    exact ⟨⟨a,b,perm.mem_iff.mpr first,notFirst,positive⟩,
      ⟨c,d,perm.mem_iff.mpr second,notSecond,negative⟩⟩

/-- Choose an internally local negative cycle starting at the positive target
    of one of its external delocalizing conflicts. -/
theorem rotate_to_external_positive_target (G : Network V)
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G) (u : V) (vertices : List V)
    (internal : InternalLocalNegativeCycle G u vertices) :
    ∃ (start negativeTarget source : V) (ordered : List V), ordered.Perm vertices ∧
      InternalLocalNegativeCycle G start ordered ∧ ordered.headD start = start ∧
      source ∉ ordered ∧ negativeTarget ∈ ordered ∧ negativeTarget ≠ start ∧
      G.positive source start ∧ G.negative source negativeTarget := by
  classical
  obtain ⟨distinct, cycle, internalFree⟩ := internal
  obtain ⟨s, outside, conflict⟩ := negative_cycle_has_external_conflict G disjoint noCycle u vertices distinct cycle internalFree
  obtain ⟨p,q,pIn,qIn,ne,positive,negative⟩ := external_conflict_targets G u vertices disjoint
    cycle.start_eq_head.symm cycle.negative_nonempty s conflict
  obtain ⟨left,right,eq⟩ := split_list_at_member p vertices pIn
  subst vertices
  let ordered := (p :: right) ++ left
  have perm : ordered.Perm (left ++ p :: right) := List.perm_append_comm
  obtain ⟨unique, rotated⟩ := rotate_global_cycle G u p left right disjoint distinct cycle
  have edgePerm := rotate_cycle_edges left right p u cycle.start_eq_head.symm
  have internalFree' : ∀ j ∈ ordered, ¬ cycleConflict G ordered p j := by
    intro j member conflict'
    exact internalFree j (perm.mem_iff.mp member) ((cycle_conflict_perm G _ _ _ _ _ edgePerm).mp conflict')
  exact ⟨p,q,s,ordered,perm,⟨unique,rotated,internalFree'⟩,by simp [ordered],
    fun member => outside (perm.mem_iff.mp member),perm.mem_iff.mpr qIn,Ne.symm ne,positive,negative⟩

/-- Enumerate an anchored finite graph by the cycle vertices, its external
    source, and then the remaining vertices in their natural order. -/
def anchorOrdering (vertices : List (Fin n)) (source : Fin n) : List (Fin n) :=
  vertices ++ [source] ++ ((List.finRange n).filter (fun i => !(vertices.contains i || i == source)))

theorem anchorOrdering_complete (vertices : List (Fin n)) (source i : Fin n) :
    i ∈ anchorOrdering vertices source := by
  by_cases member : i ∈ vertices
  · simp [anchorOrdering, member]
  · by_cases eq : i = source
    · subst i
      simp [anchorOrdering]
    · simp [anchorOrdering, member, eq, List.mem_finRange]

theorem anchorOrdering_nodup (vertices : List (Fin n)) (source : Fin n)
    (unique : vertices.Nodup) (outside : source ∉ vertices) : (anchorOrdering vertices source).Nodup := by
  unfold anchorOrdering
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨unique, by simp, ?_⟩, List.Sublist.nodup List.filter_sublist (List.nodup_finRange n), ?_⟩
  · intro a member b bMember eq
    have eqB : b = source := by simpa using bMember
    have same : a = source := eq.trans eqB
    exact outside (same ▸ member)
  · intro a member b bMember eq
    subst b
    have absent := (List.mem_filter.mp bMember).2
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at absent
    rcases List.mem_append.mp member with inCycle | inSource
    · exact Bool.noConfusion (absent.1.symm.trans (List.contains_iff_mem.mpr inCycle))
    · exact absent.2 (by simpa using inSource)

theorem anchorOrdering_length (vertices : List (Fin n)) (source : Fin n)
    (unique : vertices.Nodup) (outside : source ∉ vertices) : (anchorOrdering vertices source).length = n := by
  have bound := (anchorOrdering_nodup vertices source unique outside).length_le_of_subset
    (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  have reverseBound := (List.nodup_finRange n).length_le_of_subset
    (l₂ := anchorOrdering vertices source) (fun i _ => anchorOrdering_complete vertices source i)
  simp at bound reverseBound
  omega

/-- The anchor ordering gives an actual bijection of the original finite
    vertex set, rather than just selecting a list of labels. -/
def anchorRelabel (vertices : List (Fin n)) (source : Fin n)
    (unique : vertices.Nodup) (outside : source ∉ vertices) : VertexRelabel (Fin n) (Fin n) where
  forward i := (anchorOrdering vertices source)[i.val]'(by rw [anchorOrdering_length vertices source unique outside]; exact i.isLt)
  backward i := ⟨(anchorOrdering vertices source).idxOf i,
    by
      have lt : (anchorOrdering vertices source).idxOf i < (anchorOrdering vertices source).length :=
        List.idxOf_lt_length_iff.mpr (anchorOrdering_complete vertices source i)
      simpa only [anchorOrdering_length vertices source unique outside] using lt⟩
  leftInverse i := by
    apply Fin.ext
    have bound : (anchorOrdering vertices source).idxOf
        ((anchorOrdering vertices source)[i.val]'(by rw [anchorOrdering_length vertices source unique outside]; exact i.isLt)) <
          (anchorOrdering vertices source).length := List.idxOf_lt_length_iff.mpr (List.getElem_mem _)
    exact (List.Nodup.getElem_inj (anchorOrdering_nodup vertices source unique outside)).mp (List.getElem_idxOf bound)
  rightInverse i := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (anchorOrdering_complete vertices source i))

/-- The cycle occupies exactly the first `vertices.length` labels. -/
theorem anchor_length_lt (vertices : List (Fin n)) (source : Fin n)
    (unique : vertices.Nodup) (outside : source ∉ vertices) : vertices.length < n := by
  have length := anchorOrdering_length vertices source unique outside
  simp only [anchorOrdering, List.length_append, List.length_cons, List.length_nil] at length
  omega

theorem anchor_forward_cycle_vertex (vertices : List (Fin n)) (source : Fin n)
    (unique : vertices.Nodup) (outside : source ∉ vertices) (i : Nat) (bound : i < vertices.length) :
    (anchorRelabel vertices source unique outside).forward ⟨i, Nat.lt_trans bound (anchor_length_lt vertices source unique outside)⟩ = vertices[i] := by
  change (anchorOrdering vertices source)[i]'_ = vertices[i]
  simp only [anchorOrdering]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left bound]

theorem anchor_forward_external_vertex (vertices : List (Fin n)) (source : Fin n)
    (unique : vertices.Nodup) (outside : source ∉ vertices) :
    (anchorRelabel vertices source unique outside).forward ⟨vertices.length, anchor_length_lt vertices source unique outside⟩ = source := by
  change (anchorOrdering vertices source)[vertices.length]'_ = source
  simp only [anchorOrdering]
  rw [List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]
  simp

/-- Relabel every vertex of a global signed walk using the inverse permutation. -/
theorem relabel_marked_walk (G : Network B) (r : VertexRelabel A B)
    {u v : B} {vertices : List B} {parity : Bool}
    (walk : MarkedWalk G.positive G.negative u v vertices parity) :
    MarkedWalk (relabelNetwork G r).positive (relabelNetwork G r).negative
      (r.backward u) (r.backward v) (vertices.map r.backward) parity := by
  induction walk with
  | nil u => exact MarkedWalk.nil (r.backward u)
  | pos edge tail ih => exact MarkedWalk.pos (by simpa [relabelNetwork, r.rightInverse] using edge) ih
  | neg edge tail ih => exact MarkedWalk.neg (by simpa [relabelNetwork, r.rightInverse] using edge) ih

/-- Renaming source vertices maps their directed edge lists pointwise. -/
theorem walkEdges_map (f : A → B) (vertices : List A) (final : A) :
    walkEdges (vertices.map f) (f final) = (walkEdges vertices final).map (Prod.map f f) := by
  induction vertices with
  | nil => rfl
  | cons a rest ih =>
    change (f a, (rest.map f).headD (f final)) :: walkEdges (rest.map f) (f final) =
      (f a, f (rest.headD final)) :: (walkEdges rest final).map (Prod.map f f)
    rw [ih]
    cases rest <;> rfl

/-- The delocalizing conflict predicate is invariant under finite vertex
    renaming, including which coordinate imposes the conflict. -/
theorem cycle_conflict_relabel (G : Network B) (r : VertexRelabel A B)
    (vertices : List B) (u : B) (source : A) :
    cycleConflict (relabelNetwork G r) (vertices.map r.backward) (r.backward u) source ↔
      cycleConflict G vertices u (r.forward source) := by
  simp only [cycleConflict, requiredPositive, requiredNegative, walkEdges_map, List.mem_map]
  constructor
  · rintro ⟨⟨a,b,⟨⟨a',b'⟩,member,eq⟩,ne,positive⟩,
      ⟨c,d,⟨⟨c',d'⟩,member',eq'⟩,ne',negative⟩⟩
    have ha : r.backward a' = a := congrArg Prod.fst eq
    have hb : r.backward b' = b := congrArg Prod.snd eq
    have hc : r.backward c' = c := congrArg Prod.fst eq'
    have hd : r.backward d' = d := congrArg Prod.snd eq'
    subst a; subst b; subst c; subst d
    exact ⟨⟨a',b',member,fun same => ne (by rw [← same, r.leftInverse]),
        by simpa [relabelNetwork, r.rightInverse] using positive⟩,
      ⟨c',d',member',fun same => ne' (by rw [← same, r.leftInverse]),
        by simpa [relabelNetwork, r.rightInverse] using negative⟩⟩
  · rintro ⟨⟨a,b,member,ne,positive⟩,⟨c,d,member',ne',negative⟩⟩
    exact ⟨⟨r.backward a,r.backward b,⟨(a,b),member,rfl⟩,
        fun same => ne (by rw [same, r.rightInverse]),
        by simpa [relabelNetwork, r.rightInverse] using positive⟩,
      ⟨r.backward c,r.backward d,⟨(c,d),member',rfl⟩,
        fun same => ne' (by rw [same, r.rightInverse]),
        by simpa [relabelNetwork, r.rightInverse] using negative⟩⟩

/-- Distinctness and internal conflict-freeness survive relabeling. -/
theorem relabel_internal_cycle (G : Network B) (r : VertexRelabel A B)
    (u : B) (vertices : List B) (internal : InternalLocalNegativeCycle G u vertices) :
    InternalLocalNegativeCycle (relabelNetwork G r) (r.backward u) (vertices.map r.backward) := by
  obtain ⟨distinct, walk, free⟩ := internal
  refine ⟨?_, relabel_marked_walk G r walk, ?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    exact distinct.imp (fun ne eq => ne (by simpa [r.rightInverse] using congrArg r.forward eq))
  · intro j member conflict
    obtain ⟨a, inCycle, eq⟩ := List.mem_map.mp member
    subst j
    exact free a inCycle (by rw [← r.rightInverse a]; exact (cycle_conflict_relabel G r vertices u _).mp conflict)

/-- The initial consecutive labels of an anchor cycle. -/
def anchorIndices (n k : Nat) (bound : k < n) : List (Fin n) :=
  List.ofFn fun i : Fin k => ⟨i.val, Nat.lt_trans i.isLt bound⟩

theorem anchor_indices_eq (vertices : List (Fin n)) (source : Fin n)
    (unique : vertices.Nodup) (outside : source ∉ vertices) :
    vertices.map (anchorRelabel vertices source unique outside).backward =
      anchorIndices n vertices.length (anchor_length_lt vertices source unique outside) := by
  apply List.ext_get
  · simp [anchorIndices]
  · intro i hLeft hRight
    have bound : i < vertices.length := by simpa using hLeft
    simp only [List.get_eq_getElem, List.getElem_map, anchorIndices, List.getElem_ofFn]
    apply (anchorRelabel vertices source unique outside).injective
    rw [(anchorRelabel vertices source unique outside).rightInverse]
    exact (anchor_forward_cycle_vertex vertices source unique outside i bound).symm

def VertexRelabel.reverse (r : VertexRelabel A B) : VertexRelabel B A :=
  ⟨r.backward, r.forward, r.rightInverse, r.leftInverse⟩

theorem relabel_network_back (G : Network B) (r : VertexRelabel A B) :
    relabelNetwork (relabelNetwork G r) r.reverse = G := by
  cases G with
  | mk positive negative =>
    simp [relabelNetwork, VertexRelabel.reverse, r.rightInverse]

/-- The root, external delimiter and external-arc distance used by the
    anchored formula after a bijective renaming. -/
structure LabeledAnchor (G : Network (Fin n)) where
  length : Nat
  distance : Nat
  lengthLower : 2 ≤ length
  lengthUpper : length < n
  distancePositive : 0 < distance
  distanceUpper : distance < length
  relabel : VertexRelabel (Fin n) (Fin n)
  internalCycle : InternalLocalNegativeCycle (relabelNetwork G relabel) ⟨0, by omega⟩
    (anchorIndices n length lengthUpper)
  positiveExternal : (relabelNetwork G relabel).positive ⟨length,lengthUpper⟩ ⟨0,by omega⟩
  negativeExternal : (relabelNetwork G relabel).negative ⟨length,lengthUpper⟩ ⟨distance,by omega⟩
  shorterConflict : ∀ u vertices, vertices.length < length → vertices.Nodup →
    MarkedWalk (relabelNetwork G relabel).positive (relabelNetwork G relabel).negative u u vertices true →
    ∃ j ∈ vertices, cycleConflict (relabelNetwork G relabel) vertices u j

/-- Existence of an internally local negative cycle yields a well-formed
    anchored case under bijective vertex renaming. -/
theorem labeled_anchor_exists (G : Network (Fin n))
    (disjoint : ∀ a b, G.positive a b → ¬ G.negative a b)
    (noCycle : NoDerivativeNegativeCycle G)
    (noPositiveLoop : ∀ i, ¬ G.positive i i) (noNegativeLoop : ∀ i, ¬ G.negative i i)
    (existsInternal : ∃ u vertices, InternalLocalNegativeCycle G u vertices) : Nonempty (LabeledAnchor G) := by
  classical
  obtain ⟨u, vertices, cycle, shortest⟩ := shortest_internal_cycle G existsInternal
  obtain ⟨start,q,source,ordered,orderedPerm,internal,closed,outside,qIn,ne,positive,negative⟩ :=
    rotate_to_external_positive_target G disjoint noCycle u vertices cycle
  obtain ⟨lower,upper⟩ := internal_cycle_length_bounds G start ordered disjoint noCycle noPositiveLoop noNegativeLoop internal
  let k := ordered.length
  let d := ordered.idxOf q
  let r := anchorRelabel ordered source internal.1 outside
  have hd : d < k := List.idxOf_lt_length_iff.mpr qIn
  have hzero : 0 < ordered.length := by omega
  have first : ordered[0] = start := by
    cases ordered with
    | nil => simp at hzero
    | cons a rest => exact closed
  have qAt : ordered[d] = q := List.getElem_idxOf hd
  have dpos : 0 < d := by
    by_cases zero : d = 0
    · exfalso
      exact ne (by simpa [zero, first] using qAt.symm)
    · omega
  have rootMap : r.forward ⟨0,by omega⟩ = start :=
    (anchor_forward_cycle_vertex ordered source internal.1 outside 0 hzero).trans first
  have targetMap : r.forward ⟨d,by omega⟩ = q :=
    (anchor_forward_cycle_vertex ordered source internal.1 outside d hd).trans qAt
  have sourceMap : r.forward ⟨k,upper⟩ = source := anchor_forward_external_vertex ordered source internal.1 outside
  have rotated := relabel_internal_cycle G r start ordered internal
  have rootInverse : r.backward start = ⟨0,by omega⟩ :=
    (congrArg r.backward rootMap).symm.trans (r.leftInverse _)
  rw [rootInverse, anchor_indices_eq ordered source internal.1 outside] at rotated
  refine ⟨⟨k,d,lower,upper,dpos,hd,r,rotated,?_,?_,?_⟩⟩
  · change G.positive (r.forward ⟨k,upper⟩) (r.forward ⟨0,by omega⟩)
    rw [sourceMap, rootMap]
    exact positive
  · change G.negative (r.forward ⟨k,upper⟩) (r.forward ⟨d,by omega⟩)
    rw [sourceMap, targetMap]
    exact negative
  · intro w sources less distinct walk
    by_cases conflict : ∃ j ∈ sources, cycleConflict (relabelNetwork G r) sources w j
    · exact conflict
    · exfalso
      have internal' : InternalLocalNegativeCycle (relabelNetwork G r) w sources :=
        ⟨distinct,walk,fun j member h => conflict ⟨j,member,h⟩⟩
      have original := relabel_internal_cycle (relabelNetwork G r) r.reverse w sources internal'
      rw [relabel_network_back G r] at original
      have shorter : (sources.map r.reverse.backward).length < vertices.length := by
        simp only [List.length_map]
        have sameLength := orderedPerm.length_eq
        omega
      obtain ⟨j,member,h⟩ := shortest (r.reverse.backward w) (sources.map r.reverse.backward) shorter original.1 original.2.1
      exact original.2.2 j member h

/-- An odd signed triangle with no one-negative-edge cycle consists of three
    negative arcs. This justifies pinning sign mask seven in triangle cases. -/
theorem triangle_all_negative (G : Network V) (a b c : V)
    (disjoint : ∀ j i, G.positive j i → ¬ G.negative j i)
    (noSingle : ∀ j i, Reach G.positive i j → ¬ G.negative j i)
    (cycle : MarkedWalk G.positive G.negative a a [a,b,c] true) :
    G.negative a b ∧ G.negative b c ∧ G.negative c a := by
  classical
  have ab := cycle.edges_present a b (by simp [walkEdges])
  have bc := cycle.edges_present b c (by simp [walkEdges])
  have ca := cycle.edges_present c a (by simp [walkEdges])
  have parity := marked_walk_parity G disjoint cycle
  simp only [pathParity, walkEdges, List.headD_cons, List.headD_nil, List.foldr_cons,
    List.foldr_nil, Bool.xor_false] at parity
  rcases ab with ab | ab <;> rcases bc with bc | bc <;> rcases ca with ca | ca
  · simp [assignmentOfNetwork, disjoint a b ab, disjoint b c bc, disjoint c a ca] at parity
  · exact False.elim (noSingle c a (Reach.cons ab (Reach.cons bc (Reach.refl c))) ca)
  · exact False.elim (noSingle b c (Reach.cons ca (Reach.cons ab (Reach.refl b))) bc)
  · simp [assignmentOfNetwork, disjoint a b ab, bc, ca] at parity
  · exact False.elim (noSingle a b (Reach.cons bc (Reach.cons ca (Reach.refl a))) ab)
  · simp [assignmentOfNetwork, ab, disjoint b c bc, ca] at parity
  · simp [assignmentOfNetwork, ab, bc, disjoint c a ca] at parity
  · exact ⟨ab,bc,ca⟩

#print axioms triangle_all_negative
#print axioms labeled_anchor_exists
#print axioms anchor_forward_external_vertex
#print axioms relabel_internal_cycle
#print axioms anchorRelabel
#print axioms rotate_to_external_positive_target
#print axioms external_conflict_targets
#print axioms rotate_global_cycle

end AndNet

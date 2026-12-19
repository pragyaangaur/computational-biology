module

public import AnchorOrderingEncoding

@[expose] public section

namespace AndNet

/-- A shortest negative triangle anchor may be replaced by any eligible
negative triangle of the same distance, since all shorter cycles still have
an internal conflict. -/
structure ChosenTriangleAnchor {G : Network (Fin n)} (old : LabeledAnchor G) (triangle : Fin n × Fin n × Fin n × Fin n) where
  anchor : LabeledAnchor (relabelNetwork G old.relabel)
  lengthEq : anchor.length = 3
  distanceEq : anchor.distance = old.distance
  rootMap : anchor.relabel.forward anchor.parameters.start = triangle.1

def eligibleTriangleAnchor (G : Network (Fin n)) (old : LabeledAnchor G)
    (length : old.length = 3) (triangle : Fin n × Fin n × Fin n × Fin n)
    (eligible : EligibleTriangle (relabelNetwork G old.relabel) old.distance triangle)
    (disjoint : ∀ a b, (relabelNetwork G old.relabel).positive a b →
      ¬ (relabelNetwork G old.relabel).negative a b)
    (noPositiveLoop : ∀ i, ¬ (relabelNetwork G old.relabel).positive i i)
    (noNegativeLoop : ∀ i, ¬ (relabelNetwork G old.relabel).negative i i) :
    ChosenTriangleAnchor old triangle := by
  classical
  let H := relabelNetwork G old.relabel
  let a := triangle.1
  let b := triangle.2.1
  let c := triangle.2.2.1
  let source := triangle.2.2.2
  have lower := old.lengthLower
  have upper := old.lengthUpper
  have distancePositive := old.distancePositive
  have distanceUpper := old.distanceUpper
  have cond : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ source ≠ a ∧ source ≠ b ∧ source ≠ c ∧
      H.negative a b ∧ H.negative b c ∧ H.negative c a ∧ H.positive source a ∧
      H.negative source (if old.distance = 1 then b else c) := eligible
  obtain ⟨ab,ac,bc,sa,sb,sc,negAB,negBC,negCA,posSource,negSource⟩ := cond
  let vertices := [a,b,c]
  have internal := negative_triangle_internal H a b c ab ac bc negAB negBC negCA noPositiveLoop noNegativeLoop disjoint
  have distinct : vertices.Nodup := internal.1
  have outside : source ∉ vertices := by simp [vertices,sa,sb,sc]
  let r := anchorRelabel vertices source distinct outside
  let root : Fin n := ⟨0,by omega⟩
  let external : Fin n := ⟨3,by omega⟩
  let target : Fin n := ⟨old.distance,by omega⟩
  have rootMap : r.forward root = a := by
    exact anchor_forward_cycle_vertex vertices source distinct outside 0 (by simp [vertices])
  have sourceMap : r.forward external = source := by
    exact anchor_forward_external_vertex vertices source distinct outside
  have targetMap : r.forward target = if old.distance = 1 then b else c := by
    have range : old.distance = 1 ∨ old.distance = 2 := by omega
    rcases range with first | second
    · have targetFirst : target = ⟨1,by omega⟩ := Fin.ext first
      rw [targetFirst,ite_eq_left first]
      exact anchor_forward_cycle_vertex vertices source distinct outside 1 (by simp [vertices])
    · have targetSecond : target = ⟨2,by omega⟩ := Fin.ext second
      rw [targetSecond,ite_eq_right (by omega)]
      exact anchor_forward_cycle_vertex vertices source distinct outside 2 (by simp [vertices])
  have rootBackward : r.backward a = root := (congrArg r.backward rootMap).symm.trans (r.leftInverse root)
  have rotated := relabel_internal_cycle H r a vertices internal
  rw [rootBackward,anchor_indices_eq vertices source distinct outside] at rotated
  refine ⟨⟨3,old.distance,by decide,by omega,distancePositive,by omega,r,?_,?_,?_,?_⟩,rfl,rfl,rootMap⟩
  · exact rotated
  · change H.positive (r.forward external) (r.forward root)
    rw [sourceMap,rootMap]
    exact posSource
  · change H.negative (r.forward external) (r.forward target)
    rw [sourceMap,targetMap]
    exact negSource
  · intro u cycle shorter unique negative
    by_cases conflict : ∃ j ∈ cycle, cycleConflict (relabelNetwork H r) cycle u j
    · exact conflict
    · exfalso
      have absent : InternalLocalNegativeCycle (relabelNetwork H r) u cycle :=
        ⟨unique,negative,fun j member h => conflict ⟨j,member,h⟩⟩
      have original := relabel_internal_cycle (relabelNetwork H r) r.reverse u cycle absent
      rw [relabel_network_back H r] at original
      have less : (cycle.map r.reverse.backward).length < old.length := by simpa [length] using shorter
      obtain ⟨j,member,h⟩ := old.shorterConflict _ _ less original.1 original.2.1
      exact original.2.2 j member h

theorem eligible_triangle_relabel_iff (G : Network (Fin n)) (r : VertexRelabel (Fin n) (Fin n))
    (distance : Nat) (a b c source : Fin n) :
    EligibleTriangle (relabelNetwork G r) distance (a,b,c,source) ↔
      EligibleTriangle G distance (r.forward a,r.forward b,r.forward c,r.forward source) := by
  have injectiveEq : ∀ u v : Fin n, r.forward u = r.forward v ↔ u = v := by
    intro u v
    exact ⟨r.injective,congrArg r.forward⟩
  simp [EligibleTriangle,relabelNetwork,injectiveEq]
  by_cases d : distance = 1 <;> simp [d]

def TriangleMinDegree (G : Network (Fin n)) (p : AnchorParameters n) : Prop :=
  p.length = 3 → ∀ t, EligibleTriangle G p.distance t →
    positiveIndegree G p.start + negativeIndegree G p.start ≤
      positiveIndegree G t.1 + negativeIndegree G t.1

theorem negative_triangle_anchor_eligible (G : Network (Fin n)) (anchor : LabeledAnchor G)
    (length : anchor.length = 3)
    (conditions : FiniteMinimalConditions (relabelNetwork G anchor.relabel))
    (disjoint : ∀ a b, (relabelNetwork G anchor.relabel).positive a b →
      ¬ (relabelNetwork G anchor.relabel).negative a b)
    (noCycle : NoDerivativeNegativeCycle (relabelNetwork G anchor.relabel))
    (noFixed : ∀ x, ¬ fixed (relabelNetwork G anchor.relabel) x) :
    ∃ t, EligibleTriangle (relabelNetwork G anchor.relabel) anchor.distance t := by
  classical
  let H := relabelNetwork G anchor.relabel
  let p := anchor.parameters
  have upper := anchor.lengthUpper
  have lower := anchor.lengthLower
  have dp := anchor.distancePositive
  have du := anchor.distanceUpper
  let a := p.start
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let source := p.source
  have pLength : p.length = 3 := length
  have listEq : p.vertices = [a,b,c] := triangle_anchor_vertices p pLength
  have cycle : MarkedWalk H.positive H.negative a a p.vertices true := anchor.internalCycle.2.1
  rw [listEq] at cycle
  have localNoCycle : NoNegativeCycle H := by
    intro x start vertices distinct cycle
    exact no_local_negative_walk_of_derivative H noCycle disjoint x start cycle.unmarked
  have noSingle : ∀ j i, Reach H.positive i j → ¬ H.negative j i :=
    fun j i path => positive_closure_of_no_negative_cycle H j j i conditions.zeroFaces noFixed localNoCycle
      (Reach.refl j) path
  obtain ⟨ab,bc,ca⟩ := triangle_all_negative H a b c disjoint noSingle cycle
  have abNe : a ≠ b := fun eq => Nat.noConfusion (congrArg Fin.val eq)
  have acNe : a ≠ c := fun eq => Nat.noConfusion (congrArg Fin.val eq)
  have bcNe : b ≠ c := by
    intro eq
    have values : (1 : Nat) = 2 := congrArg Fin.val eq
    omega
  have saNe : source ≠ a := by
    intro eq
    have values : anchor.length = 0 := congrArg Fin.val eq
    omega
  have sbNe : source ≠ b := by
    intro eq
    have values : anchor.length = 1 := congrArg Fin.val eq
    omega
  have scNe : source ≠ c := by
    intro eq
    have values : anchor.length = 2 := congrArg Fin.val eq
    omega
  have targetEq : p.negativeTarget = if anchor.distance = 1 then b else c := by
    by_cases d : anchor.distance = 1
    · rw [ite_eq_left d]
      exact Fin.ext d
    · rw [ite_eq_right d]
      apply Fin.ext
      change anchor.distance = 2
      omega
  have sourceNegative : H.negative source (if anchor.distance = 1 then b else c) := by
    rw [← targetEq]
    exact anchor.negativeExternal
  exact ⟨(a,b,c,source),abNe,acNe,bcNe,saNe,sbNe,scNe,ab,bc,ca,anchor.positiveExternal,sourceNegative⟩

theorem select_minimum_triangle (G : Network (Fin n)) (anchor : LabeledAnchor G)
    (conditions : FiniteMinimalConditions (relabelNetwork G anchor.relabel))
    (disjoint : ∀ a b, (relabelNetwork G anchor.relabel).positive a b →
      ¬ (relabelNetwork G anchor.relabel).negative a b)
    (noCycle : NoDerivativeNegativeCycle (relabelNetwork G anchor.relabel))
    (noFixed : ∀ x, ¬ fixed (relabelNetwork G anchor.relabel) x) :
    ∃ choice : LabeledAnchor (relabelNetwork G anchor.relabel),
      choice.length = anchor.length ∧ choice.distance = anchor.distance ∧
      TriangleMinDegree (relabelNetwork (relabelNetwork G anchor.relabel) choice.relabel) choice.parameters := by
  classical
  let H := relabelNetwork G anchor.relabel
  by_cases triangle : anchor.length = 3
  · obtain ⟨t,eligible,minimal⟩ := minimum_triangle_indegree H anchor.distance
      (negative_triangle_anchor_eligible G anchor triangle conditions disjoint noCycle noFixed)
    let choice := eligibleTriangleAnchor G anchor triangle t eligible disjoint conditions.noPositiveLoop conditions.noNegativeLoop
    refine ⟨choice.anchor,choice.lengthEq.trans triangle.symm,choice.distanceEq,?_⟩
    intro _ other eligibleOther
    let r := choice.anchor.relabel
    let a := other.1
    let b := other.2.1
    let c := other.2.2.1
    let source := other.2.2.2
    have mapped : EligibleTriangle H anchor.distance (r.forward a,r.forward b,r.forward c,r.forward source) := by
      rw [← choice.distanceEq]
      exact (eligible_triangle_relabel_iff H r choice.anchor.distance a b c source).mp eligibleOther
    have bound := minimal (r.forward a,r.forward b,r.forward c,r.forward source) mapped
    change positiveIndegree (relabelNetwork H r) choice.anchor.parameters.start +
      negativeIndegree (relabelNetwork H r) choice.anchor.parameters.start ≤
      positiveIndegree (relabelNetwork H r) a + negativeIndegree (relabelNetwork H r) a
    rw [relabel_positive_indegree H r choice.anchor.parameters.start,
      relabel_negative_indegree H r choice.anchor.parameters.start,
      relabel_positive_indegree H r a,relabel_negative_indegree H r a,choice.rootMap]
    exact bound
  · let identity : VertexRelabel (Fin n) (Fin n) := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
    let choice := anchor.relabelSuffix identity (fun _ _ => rfl)
    exact ⟨choice,rfl,rfl,fun h => False.elim (triangle h)⟩

theorem triangle_min_degree_relabel (G : Network (Fin n)) (p : AnchorParameters n)
    (r : VertexRelabel (Fin n) (Fin n)) (startFixed : r.forward p.start = p.start)
    (minimum : TriangleMinDegree G p) : TriangleMinDegree (relabelNetwork G r) p := by
  intro length other eligible
  let a := other.1
  let b := other.2.1
  let c := other.2.2.1
  let source := other.2.2.2
  have mapped := (eligible_triangle_relabel_iff G r p.distance a b c source).mp eligible
  have bound := minimum length (r.forward a,r.forward b,r.forward c,r.forward source) mapped
  change positiveIndegree (relabelNetwork G r) p.start + negativeIndegree (relabelNetwork G r) p.start ≤
    positiveIndegree (relabelNetwork G r) a + negativeIndegree (relabelNetwork G r) a
  rw [relabel_positive_indegree G r p.start,relabel_negative_indegree G r p.start,
    relabel_positive_indegree G r a,relabel_negative_indegree G r a,startFixed]
  exact bound

def eligibleTriangleExpression (distance : Nat) (a b c source : Fin n) : Expr (InputAtom (Fin n)) :=
  Expr.all [
    .constant (decide (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ source ≠ a ∧ source ≠ b ∧ source ≠ c)),
    negativeAtom a b,negativeAtom b c,negativeAtom c a,positiveAtom source a,
    negativeAtom source (if distance = 1 then b else c)]

theorem eligible_triangle_expression_iff (G : Network (Fin n)) (distance : Nat) (a b c source : Fin n) :
    (eligibleTriangleExpression distance a b c source).evaluate (assignmentOfNetwork G) = true ↔
      EligibleTriangle G distance (a,b,c,source) := by
  classical
  simp [eligibleTriangleExpression,Expr.all_evaluate,Expr.evaluate,EligibleTriangle,
    negative_atom_iff,positive_atom_iff,List.all_cons,and_assoc]

def eligibleStartExpression (n distance : Nat) (a : Fin n) : Expr (InputAtom (Fin n)) :=
  Expr.any ((List.finRange n).flatMap fun b => (List.finRange n).flatMap fun c =>
    (List.finRange n).map fun source => eligibleTriangleExpression distance a b c source)

theorem eligible_start_expression_iff (G : Network (Fin n)) (distance : Nat) (a : Fin n) :
    (eligibleStartExpression n distance a).evaluate (assignmentOfNetwork G) = true ↔
      ∃ b c source, EligibleTriangle G distance (a,b,c,source) := by
  classical
  simp [eligibleStartExpression,Expr.any_evaluate,List.any_eq_true,List.mem_flatMap,List.mem_map,
    eligible_triangle_expression_iff]

def totalDegreeExpressions (n : Nat) (i : Fin n) : List (Expr (InputAtom (Fin n))) :=
  degreeBits n i false ++ degreeBits n i true

theorem total_degree_expression_value (G : Network (Fin n)) (i : Fin n) :
    ((totalDegreeExpressions n i).filter (Expr.evaluate (assignmentOfNetwork G))).length =
      positiveIndegree G i + negativeIndegree G i := by
  simp [totalDegreeExpressions,List.filter_append,degree_bits_value]

def triangleMinDegreeAssertions (p : AnchorParameters n) : List (Expr (InputAtom (Fin n))) :=
  if p.length = 3 then (List.finRange n).map fun i =>
    .or (.not (eligibleStartExpression n p.distance i))
      (countLEExpr (totalDegreeExpressions n p.start) (totalDegreeExpressions n i))
  else []

theorem triangle_min_degree_assertions_valid (G : Network (Fin n)) (p : AnchorParameters n)
    (minimum : TriangleMinDegree G p) :
    ∀ e ∈ triangleMinDegreeAssertions p, e.evaluate (assignmentOfNetwork G) = true := by
  classical
  intro e member
  by_cases length : p.length = 3
  · simp only [triangleMinDegreeAssertions,length,ite_true] at member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    simp only [Expr.evaluate,Bool.or_eq_true]
    by_cases eligible : ∃ b c source, EligibleTriangle G p.distance (i,b,c,source)
    · obtain ⟨b,c,source,found⟩ := eligible
      apply Or.inr
      apply count_le_expr_valid
      rw [total_degree_expression_value,total_degree_expression_value]
      exact minimum length (i,b,c,source) found
    · apply Or.inl
      have absent : (eligibleStartExpression n p.distance i).evaluate (assignmentOfNetwork G) = false :=
        Bool.eq_false_iff.mpr (fun h => eligible ((eligible_start_expression_iff G p.distance i).mp h))
      rw [absent]
      rfl
  · simp [triangleMinDegreeAssertions,length] at member

#print axioms eligibleTriangleAnchor
#print axioms eligible_triangle_relabel_iff
#print axioms select_minimum_triangle
#print axioms triangle_min_degree_assertions_valid

end AndNet

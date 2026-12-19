module

public import FaceEncoding
public import AncestorEncoding

@[expose] public section

namespace AndNet

def faceAtom (fixed : List (V × Bool)) (i : V) : Expr (InputAtom V) := .atom (.face fixed i)

theorem face_atom_iff (G : Network V) (fixed : List (V × Bool)) (i : V) :
    (faceAtom fixed i).evaluate (assignmentOfNetwork G) = true ↔ selectedFace G fixed i := by
  classical
  simp [faceAtom, Expr.evaluate, assignmentOfNetwork]

def symbolicRow (vertices : List V) (fixed : List (V × Bool)) (i : V) : Expr (InputAtom V) :=
  Expr.all (vertices.map fun j =>
    .and (.or (.not (positiveAtom j i)) (faceAtom fixed j))
      (.or (.not (negativeAtom j i)) (.not (faceAtom fixed j))))

theorem symbolic_row_iff (G : Network V) (vertices : List V) (complete : ∀ i, i ∈ vertices)
    (fixed : List (V × Bool)) (i : V) :
    (symbolicRow vertices fixed i).evaluate (assignmentOfNetwork G) = true ↔
      output G (selectedFace G fixed) i := by
  classical
  unfold symbolicRow
  rw [Expr.all_evaluate]
  simp only [List.all_map,List.all_eq_true,Function.comp_apply,Expr.evaluate,Bool.and_eq_true,
    Bool.or_eq_true]
  constructor
  · intro clauses
    constructor
    · intro j positive
      rcases (clauses j (complete j)).1 with absent | present
      · have posValue := (positive_atom_iff G j i).mpr positive
        rw [posValue] at absent
        contradiction
      · exact (face_atom_iff G fixed j).mp present
    · intro j negative present
      rcases (clauses j (complete j)).2 with absent | absentState
      · have negValue := (negative_atom_iff G j i).mpr negative
        rw [negValue] at absent
        contradiction
      · have stateValue := (face_atom_iff G fixed j).mpr present
        rw [stateValue] at absentState
        contradiction
  · intro out j _
    constructor
    · by_cases hasPositive : G.positive j i
      · exact Or.inr ((face_atom_iff G fixed j).mpr (out.1 j hasPositive))
      · apply Or.inl
        have absent : (positiveAtom j i).evaluate (assignmentOfNetwork G) = false :=
          Bool.eq_false_iff.mpr (fun h => hasPositive ((positive_atom_iff G j i).mp h))
        rw [absent]
        rfl
    · by_cases hasNegative : G.negative j i
      · apply Or.inr
        have absent : (faceAtom fixed j).evaluate (assignmentOfNetwork G) = false :=
          Bool.eq_false_iff.mpr (fun h => out.2 j hasNegative ((face_atom_iff G fixed j).mp h))
        rw [absent]
        rfl
      · apply Or.inl
        have absent : (negativeAtom j i).evaluate (assignmentOfNetwork G) = false :=
          Bool.eq_false_iff.mpr (fun h => hasNegative ((negative_atom_iff G j i).mp h))
        rw [absent]
        rfl

theorem selected_face_valid (G : Network (Fin n)) (coordinates : List (Fin n)) (values : Fin n → Bool)
    (nonempty : coordinates ≠ []) (noCycle : NoDerivativeNegativeCycle G)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    FaceChoice G (coordinates.map fun i => (i,values i)) (selectedFace G (coordinates.map fun i => (i,values i))) := by
  classical
  apply Classical.epsilon_spec
  have someCoordinate : ∃ i, i ∈ coordinates := by
    cases coordinates with
    | nil => contradiction
    | cons head tail => exact ⟨head,List.mem_cons_self ..⟩
  obtain ⟨x,fixed,free⟩ := finite_face_fixed G (fun i => i ∈ coordinates) (propState values)
    someCoordinate noCycle smaller
  refine ⟨x, ?_, ?_⟩
  · intro i b member
    obtain ⟨j,belongs,eq⟩ := List.mem_map.mp member
    cases eq
    exact fixed i belongs
  · intro i absent
    apply free i
    intro member
    exact absent ⟨values i,List.mem_map.mpr ⟨i,member,rfl⟩⟩

def symbolicFace (n : Nat) (coordinates : List (Fin n)) (values : Fin n → Bool) : List (Expr (InputAtom (Fin n))) :=
  let fixed := coordinates.map fun i => (i,values i)
  (coordinates.map fun i => if values i then faceAtom fixed i else .not (faceAtom fixed i)) ++
  (((List.finRange n).filter fun i => !coordinates.contains i).map fun i =>
    .not (.xor (faceAtom fixed i) (symbolicRow (List.finRange n) fixed i))) ++
  [Expr.any (coordinates.map fun i => .xor (faceAtom fixed i) (symbolicRow (List.finRange n) fixed i))]

theorem symbolic_face_valid (G : Network (Fin n)) (coordinates : List (Fin n)) (values : Fin n → Bool)
    (nonempty : coordinates ≠ []) (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ symbolicFace n coordinates values, e.evaluate (assignmentOfNetwork G) = true := by
  classical
  let data := coordinates.map fun i => (i,values i)
  let state := selectedFace G data
  have chosen := selected_face_valid G coordinates values nonempty noCycle smaller
  have free : ∀ i, i ∉ coordinates → (output G state i ↔ state i) := by
    intro i absent
    apply chosen.2 i
    rintro ⟨b,member⟩
    obtain ⟨j,belongs,eq⟩ := List.mem_map.mp member
    cases eq
    exact absent belongs
  have same : ∀ i, (faceAtom data i).evaluate (assignmentOfNetwork G) =
      (symbolicRow (List.finRange n) data i).evaluate (assignmentOfNetwork G) ↔
      (output G state i ↔ state i) := by
    intro i
    rw [Bool.eq_iff_iff,face_atom_iff,symbolic_row_iff G _ List.mem_finRange]
    exact ⟨Iff.symm,Iff.symm⟩
  intro e member
  simp only [symbolicFace,List.mem_append] at member
  rcases member with (fixedMember | freeMember) | mismatch
  · obtain ⟨i,belongs,rfl⟩ := List.mem_map.mp fixedMember
    have value := chosen.1 i (values i) (List.mem_map.mpr ⟨i,belongs,rfl⟩)
    cases h : values i
    · change !(faceAtom data i).evaluate (assignmentOfNetwork G) = true
      have absent : (faceAtom data i).evaluate (assignmentOfNetwork G) = false := by
        apply Bool.eq_false_iff.mpr
        intro present
        have impossible := value.mp ((face_atom_iff G data i).mp present)
        simp [h] at impossible
      rw [absent]
      rfl
    · change (faceAtom data i).evaluate (assignmentOfNetwork G) = true
      exact (face_atom_iff G data i).mpr (value.mpr h)
  · obtain ⟨i,belongs,rfl⟩ := List.mem_map.mp freeMember
    have absent : i ∉ coordinates := by
      intro present
      have check := (List.mem_filter.mp belongs).2
      rw [List.contains_iff_mem.mpr present] at check
      contradiction
    have equality := (same i).mpr (free i absent)
    simp only [Expr.evaluate]
    change !Bool.xor ((faceAtom data i).evaluate (assignmentOfNetwork G))
      ((symbolicRow (List.finRange n) data i).evaluate (assignmentOfNetwork G)) = true
    rw [equality]
    cases (symbolicRow (List.finRange n) data i).evaluate (assignmentOfNetwork G) <;> rfl
  · have equal := List.mem_singleton.mp mismatch
    subst e
    have failing : ∃ i ∈ coordinates, ¬ (output G state i ↔ state i) := by
      by_cases existsMismatch : ∃ i ∈ coordinates, ¬ (output G state i ↔ state i)
      · exact existsMismatch
      · exfalso
        apply noFixed state
        intro i
        by_cases belongs : i ∈ coordinates
        · by_cases agrees : output G state i ↔ state i
          · exact agrees
          · exact False.elim (existsMismatch ⟨i,belongs,agrees⟩)
        · exact free i belongs
    obtain ⟨i,belongs,disagrees⟩ := failing
    rw [Expr.any_evaluate]
    apply List.any_eq_true.mpr
    refine ⟨_,List.mem_map.mpr ⟨i,belongs,rfl⟩,?_⟩
    simp only [Expr.evaluate]
    have different : (faceAtom data i).evaluate (assignmentOfNetwork G) ≠
        (symbolicRow (List.finRange n) data i).evaluate (assignmentOfNetwork G) :=
      fun h => disagrees ((same i).mp h)
    change Bool.xor ((faceAtom data i).evaluate (assignmentOfNetwork G))
      ((symbolicRow (List.finRange n) data i).evaluate (assignmentOfNetwork G)) = true
    cases l : (faceAtom data i).evaluate (assignmentOfNetwork G) <;>
      cases r : (symbolicRow (List.finRange n) data i).evaluate (assignmentOfNetwork G) <;> simp_all

def symbolicFaceAssertions (n depth : Nat) : List (Expr (InputAtom (Fin n))) :=
  (faceSpecifications n depth).flatMap (fun f => symbolicFace n f.1 f.2)

theorem symbolic_face_assertions_valid (G : Network (Fin n)) (depth : Nat)
    (noCycle : NoDerivativeNegativeCycle G) (noFixed : ∀ x, ¬ fixed G x)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ symbolicFaceAssertions n depth, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  obtain ⟨spec, belongs, found⟩ := List.mem_flatMap.mp member
  have notEmpty : spec.1 ≠ [] := by
    have h := (List.mem_filter.mp belongs).2
    intro eq
    simp [eq] at h
  exact symbolic_face_valid G spec.1 spec.2 notEmpty noCycle noFixed smaller e found

def zeroFacePropagation (n : Nat) (coordinates : List (Fin n)) : List (Expr (InputAtom (Fin n))) :=
  let data := coordinates.map fun i => (i,false)
  ((List.finRange n).flatMap fun i => (List.finRange n).map fun j =>
    .not (.and (ancestorAtom j i) (.and (faceAtom data i) (.not (faceAtom data j))))) ++
  (coordinates.flatMap fun i => ((List.finRange n).filter (fun j => j != i)).map fun j =>
    .not (.and (ancestorAtom j i)
      (.and (symbolicRow (List.finRange n) data i) (.not (faceAtom data j)))))

theorem zero_face_propagation_valid (G : Network (Fin n)) (coordinates : List (Fin n))
    (nonempty : coordinates ≠ []) (noCycle : NoDerivativeNegativeCycle G)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ zeroFacePropagation n coordinates, e.evaluate (assignmentOfNetwork G) = true := by
  classical
  let data := coordinates.map fun i => (i,false)
  let state := selectedFace G data
  have selected := selected_face_valid G coordinates (fun _ => false) nonempty noCycle smaller
  have zero : ∀ i, i ∈ coordinates → ¬ state i := by
    intro i member trueI
    have impossible := (selected.1 i false (List.mem_map.mpr ⟨i,member,rfl⟩)).mp trueI
    contradiction
  have free : ∀ i, i ∉ coordinates → (output G state i ↔ state i) := by
    intro i absent
    apply selected.2 i
    rintro ⟨b,member⟩
    obtain ⟨j,belongs,eq⟩ := List.mem_map.mp member
    cases eq
    exact absent belongs
  intro e member
  rcases List.mem_append.mp member with desc | ancestors
  · obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp desc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    simp only [Expr.evaluate]
    change !((ancestorAtom j i).evaluate (assignmentOfNetwork G) &&
      ((faceAtom data i).evaluate (assignmentOfNetwork G) &&
        !(faceAtom data j).evaluate (assignmentOfNetwork G))) = true
    have absent : ((ancestorAtom j i).evaluate (assignmentOfNetwork G) &&
      ((faceAtom data i).evaluate (assignmentOfNetwork G) &&
        !(faceAtom data j).evaluate (assignmentOfNetwork G))) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      simp only [Bool.and_eq_true] at h
      have reach := (ancestor_atom_iff G j i).mp h.1
      have trueI := (face_atom_iff G data i).mp h.2.1
      have zeroJ : ¬ state j := by
        intro trueJ
        have value := (face_atom_iff G data j).mpr trueJ
        rw [value] at h
        exact Bool.noConfusion h.2.2
      exact zero_face_descendant_state G (fun v => v ∈ coordinates) state j i zero free zeroJ reach trueI
    rw [absent]
    rfl
  · obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp ancestors
    obtain ⟨j,jMember,rfl⟩ := List.mem_map.mp mem
    have different : j ≠ i := by
      intro eq
      subst j
      simpa using (List.mem_filter.mp jMember).2
    simp only [Expr.evaluate]
    change !((ancestorAtom j i).evaluate (assignmentOfNetwork G) &&
      ((symbolicRow (List.finRange n) data i).evaluate (assignmentOfNetwork G) &&
        !(faceAtom data j).evaluate (assignmentOfNetwork G))) = true
    have absent : ((ancestorAtom j i).evaluate (assignmentOfNetwork G) &&
      ((symbolicRow (List.finRange n) data i).evaluate (assignmentOfNetwork G) &&
        !(faceAtom data j).evaluate (assignmentOfNetwork G))) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      simp only [Bool.and_eq_true] at h
      have reach := (ancestor_atom_iff G j i).mp h.1
      have outI := (symbolic_row_iff G _ List.mem_finRange data i).mp h.2.1
      have trueJ : state j := by
        cases reach with
        | refl => exact False.elim (different rfl)
        | @cons a b c edge rest =>
          exact zero_face_ancestor_state G (fun v => v ∈ coordinates) state j b i zero free outI edge rest
      have value := (face_atom_iff G data j).mpr trueJ
      rw [value] at h
      exact Bool.noConfusion h.2.2
    rw [absent]
    rfl

def zeroFacePropagationAssertions (n depth : Nat) : List (Expr (InputAtom (Fin n))) :=
  ((faceSpecifications n depth).filter (fun f => f.1.all (fun i => !f.2 i))).flatMap
    (fun f => zeroFacePropagation n f.1)

theorem zero_face_propagation_assertions_valid (G : Network (Fin n)) (depth : Nat)
    (noCycle : NoDerivativeNegativeCycle G)
    (smaller : ∀ m, m < n → ∀ H : Network (Fin m), NoDerivativeNegativeCycle H → ∃ x, fixed H x) :
    ∀ e ∈ zeroFacePropagationAssertions n depth, e.evaluate (assignmentOfNetwork G) = true := by
  intro e member
  obtain ⟨spec, belongs, found⟩ := List.mem_flatMap.mp member
  have specMember := (List.mem_filter.mp belongs).1
  have notEmpty : spec.1 ≠ [] := by
    have h := (List.mem_filter.mp specMember).2
    intro eq
    simp [eq] at h
  exact zero_face_propagation_valid G spec.1 notEmpty noCycle smaller e found

#print axioms symbolic_face_assertions_valid
#print axioms zero_face_propagation_assertions_valid

end AndNet

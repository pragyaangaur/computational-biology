module

public import FiniteReduction
public import CycleAnchor
public import Std

@[expose] public section

namespace AndNet

/-- Turn any permutation of the finite vertex list into a bijection. -/
def listRelabel (order : List (Fin n)) (perm : order.Perm (List.finRange n)) : VertexRelabel (Fin n) (Fin n) where
  forward i := order[i.val]'(by simp [perm.length_eq])
  backward i := ⟨order.idxOf i, by
    have lt := List.idxOf_lt_length_iff.mpr (perm.mem_iff.mpr (List.mem_finRange i))
    simpa [perm.length_eq] using lt⟩
  leftInverse i := by
    apply Fin.ext
    have unique := perm.nodup_iff.mpr (List.nodup_finRange n)
    have bound : i.val < order.length := by simp [perm.length_eq]
    have idxBound : order.idxOf order[i.val] < order.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem bound)
    exact (List.Nodup.getElem_inj unique).mp (List.getElem_idxOf idxBound)
  rightInverse i := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (perm.mem_iff.mpr (List.mem_finRange i)))

/-- Sort only the unconstrained suffix of the vertex order. -/
def sortedSuffix (n fixed : Nat) (key : Fin n → Nat) : List (Fin n) :=
  (List.finRange n).take fixed ++ ((List.finRange n).drop fixed).mergeSort (fun a b => decide (key a ≤ key b))

theorem sortedSuffix_perm (n fixed : Nat) (key : Fin n → Nat) : (sortedSuffix n fixed key).Perm (List.finRange n) := by
  unfold sortedSuffix
  have perm := List.Perm.append_left ((List.finRange n).take fixed)
    (List.mergeSort_perm ((List.finRange n).drop fixed) (fun a b => decide (key a ≤ key b)))
  simpa using perm

theorem sortedSuffix_pairs (n fixed : Nat) (key : Fin n → Nat) :
    (((List.finRange n).drop fixed).mergeSort (fun a b => decide (key a ≤ key b))).Pairwise (fun a b => key a ≤ key b) := by
  have sorted := List.pairwise_mergeSort (le := fun a b : Fin n => decide (key a ≤ key b))
    (fun a b c first second => decide_eq_true (Nat.le_trans (of_decide_eq_true first) (of_decide_eq_true second)))
    (fun a b => by rcases Nat.le_total (key a) (key b) with h | h <;> simp [h])
    ((List.finRange n).drop fixed)
  exact sorted.imp (fun h => of_decide_eq_true h)

/-- For any numerical key, all unanchored labels can be ordered by that key
    while keeping the anchored prefix pointwise fixed. -/
theorem sorting_preserves_prefix (n fixed : Nat) (fixedBound : fixed ≤ n) (key : Fin n → Nat) :
    ∃ r : VertexRelabel (Fin n) (Fin n),
      (∀ i, i.val < fixed → r.forward i = i) ∧
      (∀ i j : Fin n, fixed ≤ i.val → i.val < j.val → key (r.forward i) ≤ key (r.forward j)) := by
  let order := sortedSuffix n fixed key
  let r := listRelabel order (sortedSuffix_perm n fixed key)
  refine ⟨r, ?_, ?_⟩
  · intro i before
    have inPrefix : i.val < ((List.finRange n).take fixed).length := by simp; omega
    change (((List.finRange n).take fixed ++ ((List.finRange n).drop fixed).mergeSort (fun a b => decide (key a ≤ key b)))[i.val]'(by simp [Nat.min_eq_left fixedBound]; omega)) = i
    rw [List.getElem_append_left inPrefix, List.getElem_take]
    exact Fin.ext (by simp)
  · intro i j after ordered
    let suffix := ((List.finRange n).drop fixed).mergeSort (fun a b => decide (key a ≤ key b))
    have prefixLength : ((List.finRange n).take fixed).length = fixed := by simp [Nat.min_eq_left fixedBound]
    have suffixLength : suffix.length = n - fixed := by simp [suffix]
    have indexI : i.val - fixed < suffix.length := by rw [suffixLength]; have := i.isLt; omega
    have indexJ : j.val - fixed < suffix.length := by rw [suffixLength]; have := j.isLt; omega
    have iMap : r.forward i = suffix[i.val - fixed] := by
      change (((List.finRange n).take fixed ++ suffix)[i.val]'(by rw [List.length_append,prefixLength,suffixLength]; have h := i.isLt; omega)) = _
      rw [List.getElem_append_right (by rw [prefixLength]; exact after)]
      simp only [prefixLength]
    have jMap : r.forward j = suffix[j.val - fixed] := by
      change (((List.finRange n).take fixed ++ suffix)[j.val]'(by rw [List.length_append,prefixLength,suffixLength]; have h := j.isLt; omega)) = _
      rw [List.getElem_append_right (by rw [prefixLength]; omega)]
      simp only [prefixLength]
    rw [iMap,jMap]
    exact (sortedSuffix_pairs n fixed key).rel_getElem_of_lt indexI indexJ (by omega)

/-- The relabeled list of all vertices is a permutation of the original list. -/
theorem relabel_finRange_perm (r : VertexRelabel (Fin n) (Fin n)) :
    ((List.finRange n).map r.forward).Perm (List.finRange n) := by
  have unique : ((List.finRange n).map r.forward).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp (fun different eq => different (r.injective eq))
  apply (List.perm_ext_iff_of_nodup unique (List.nodup_finRange n)).mpr
  intro i
  constructor
  · intro _
    exact List.mem_finRange i
  · intro _
    exact List.mem_map.mpr ⟨r.backward i, List.mem_finRange _, r.rightInverse i⟩

noncomputable def positiveIndegree (G : Network (Fin n)) (i : Fin n) : Nat := by
  classical
  exact ((List.finRange n).filter (fun j => decide (G.positive j i))).length

noncomputable def negativeIndegree (G : Network (Fin n)) (i : Fin n) : Nat := by
  classical
  exact ((List.finRange n).filter (fun j => decide (G.negative j i))).length

theorem relabel_positive_indegree (G : Network (Fin n)) (r : VertexRelabel (Fin n) (Fin n)) (i : Fin n) :
    positiveIndegree (relabelNetwork G r) i = positiveIndegree G (r.forward i) := by
  classical
  unfold positiveIndegree
  have perm := (relabel_finRange_perm r).filter (fun j => decide (G.positive j (r.forward i)))
  rw [List.filter_map] at perm
  have same : (fun j : Fin n => decide ((relabelNetwork G r).positive j i)) =
      (fun j : Fin n => decide (G.positive (r.forward j) (r.forward i))) := by
    funext j
    apply Bool.eq_iff_iff.mpr
    simp [relabelNetwork]
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  change ((List.finRange n).filter (fun j => decide ((relabelNetwork G r).positive j i))).length = _
  rw [same]
  simpa [Function.comp_def] using perm.length_eq

theorem relabel_negative_indegree (G : Network (Fin n)) (r : VertexRelabel (Fin n) (Fin n)) (i : Fin n) :
    negativeIndegree (relabelNetwork G r) i = negativeIndegree G (r.forward i) := by
  classical
  unfold negativeIndegree
  have perm := (relabel_finRange_perm r).filter (fun j => decide (G.negative j (r.forward i)))
  rw [List.filter_map] at perm
  have same : (fun j : Fin n => decide ((relabelNetwork G r).negative j i)) =
      (fun j : Fin n => decide (G.negative (r.forward j) (r.forward i))) := by
    funext j
    apply Bool.eq_iff_iff.mpr
    simp [relabelNetwork]
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  change ((List.finRange n).filter (fun j => decide ((relabelNetwork G r).negative j i))).length = _
  rw [same]
  simpa [Function.comp_def] using perm.length_eq

theorem flatMap_eq_of_mem {l : List A} {f g : A → List B}
    (same : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.flatMap_cons]
    rw [same a (List.mem_cons_self ..), ih (fun b hb => same b (List.mem_cons_of_mem _ hb))]

/-- The signed incidence signature to the anchored prefix, as used by the
    lexicographic ordering of the unanchored vertices. -/
noncomputable def anchorSignature (G : Network (Fin n)) (fixed : Nat) (i : Fin n) : List Bool := by
  classical
  exact ((List.finRange n).take fixed).flatMap fun j =>
    [decide (G.positive j i), decide (G.negative j i), decide (G.positive i j), decide (G.negative i j)]

def bitWord (bits : List Bool) : Nat := bits.foldl (fun code b => 2 * code + if b then 1 else 0) 0

noncomputable def anchoredSortKey (G : Network (Fin n)) (fixed : Nat) (i : Fin n) : Nat :=
  (bitWord (anchorSignature G fixed i) * (n + 1) + positiveIndegree G i) * (n + 1) + negativeIndegree G i

/-- Relabelings that fix the anchor preserve the signature and degree key of
    each moved vertex. -/
theorem relabel_anchor_key (G : Network (Fin n)) (fixed : Nat) (r : VertexRelabel (Fin n) (Fin n))
    (preserve : ∀ j, j.val < fixed → r.forward j = j) (i : Fin n) :
    anchoredSortKey (relabelNetwork G r) fixed i = anchoredSortKey G fixed (r.forward i) := by
  classical
  have signature : anchorSignature (relabelNetwork G r) fixed i = anchorSignature G fixed (r.forward i) := by
    unfold anchorSignature
    apply flatMap_eq_of_mem
    intro j member
    obtain ⟨index, indexBound, eq⟩ := List.getElem_of_mem member
    have before : j.val < fixed := by
      have indexBefore : index < fixed := by simp at indexBound; omega
      have value : ((List.finRange n).take fixed)[index].val = index := by rw [List.getElem_take]; simp
      rw [eq] at value
      omega
    simp [relabelNetwork, preserve j before]
  simp [anchoredSortKey, signature, relabel_positive_indegree, relabel_negative_indegree]

/-- Every anchor-preserving permutation class has a representative satisfying
    the ordering by anchor signature and positive/negative indegree. -/
theorem anchored_key_order_exists (G : Network (Fin n)) (fixed : Nat) (bound : fixed ≤ n) :
    ∃ r : VertexRelabel (Fin n) (Fin n),
      (∀ i, i.val < fixed → r.forward i = i) ∧
      (∀ i j : Fin n, fixed ≤ i.val → i.val < j.val →
        anchoredSortKey (relabelNetwork G r) fixed i ≤ anchoredSortKey (relabelNetwork G r) fixed j) := by
  obtain ⟨r, preserve, sorted⟩ := sorting_preserves_prefix n fixed bound (anchoredSortKey G fixed)
  exact ⟨r,preserve,fun i j free order => by
    rw [relabel_anchor_key G fixed r preserve, relabel_anchor_key G fixed r preserve]
    exact sorted i j free order⟩

/-- Base-`radix` packing preserves the primary key and uses the secondary key
    only when the primary keys are equal. -/
theorem packed_order (radix a b c d : Nat) (_bBound : b < radix) (dBound : d < radix)
    (ordered : a * radix + b ≤ c * radix + d) : a ≤ c ∧ (a = c → b ≤ d) := by
  constructor
  · by_cases ac : a ≤ c
    · exact ac
    · have ca : c + 1 ≤ a := by omega
      have mul : (c + 1) * radix ≤ a * radix := Nat.mul_le_mul_right radix ca
      rw [Nat.add_mul, Nat.one_mul] at mul
      omega
  · intro eq
    subst c
    omega

theorem positiveIndegree_bound (G : Network (Fin n)) (i : Fin n) : positiveIndegree G i ≤ n := by
  classical
  unfold positiveIndegree
  have h := List.length_filter_le (fun j => decide (G.positive j i)) (List.finRange n)
  simpa using h

theorem negativeIndegree_bound (G : Network (Fin n)) (i : Fin n) : negativeIndegree G i ≤ n := by
  classical
  unfold negativeIndegree
  have h := List.length_filter_le (fun j => decide (G.negative j i)) (List.finRange n)
  simpa using h

/-- Extract the primary signature and the two successive degree constraints
    from the order of the packed numerical key. -/
theorem anchored_key_components (G : Network (Fin n)) (fixed : Nat) (i j : Fin n)
    (ordered : anchoredSortKey G fixed i ≤ anchoredSortKey G fixed j) :
    bitWord (anchorSignature G fixed i) ≤ bitWord (anchorSignature G fixed j) ∧
      (bitWord (anchorSignature G fixed i) = bitWord (anchorSignature G fixed j) →
        positiveIndegree G i ≤ positiveIndegree G j ∧
          (positiveIndegree G i = positiveIndegree G j → negativeIndegree G i ≤ negativeIndegree G j)) := by
  unfold anchoredSortKey at ordered
  have packed := packed_order (n+1) _ _ _ _ (by have := negativeIndegree_bound G i; omega)
    (by have := negativeIndegree_bound G j; omega) ordered
  have primary := packed_order (n+1) _ _ _ _ (by have := positiveIndegree_bound G i; omega)
    (by have := positiveIndegree_bound G j; omega) packed.1
  refine ⟨primary.1, fun signature => ⟨primary.2 signature, ?_⟩⟩
  intro degree
  exact packed.2 (by rw [signature,degree])

/-- Accumulating a fixed binary word from any initial value. -/
theorem bitWord_with_accumulator (bits : List Bool) (acc : Nat) :
    bits.foldl (fun code b => 2 * code + if b then 1 else 0) acc = acc * 2^bits.length + bitWord bits := by
  induction bits generalizing acc with
  | nil => simp [bitWord]
  | cons b tail ih =>
    simp only [List.foldl_cons, List.length_cons, bitWord]
    rw [ih, ih]
    rw [Nat.pow_succ, Nat.add_mul]
    cases b <;> simp [Nat.mul_assoc, Nat.mul_comm, Nat.add_assoc]

/-- The leading Boolean contributes exactly the place value of the tail. -/
theorem bitWord_cons (b : Bool) (bits : List Bool) :
    bitWord (b :: bits) = (if b then 2^bits.length else 0) + bitWord bits := by
  unfold bitWord
  rw [List.foldl_cons, bitWord_with_accumulator]
  cases b <;> simp [bitWord]

theorem bitWord_bound (bits : List Bool) : bitWord bits < 2^bits.length := by
  induction bits with
  | nil => simp [bitWord]
  | cons b tail ih =>
    rw [bitWord_cons, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- For equal-length bit words, numerical order enforces the usual
    lexicographic order at every position whose earlier bits agree. -/
theorem bitWord_lex_constraint (left right : List Bool) (sameLength : left.length = right.length)
    (ordered : bitWord left ≤ bitWord right) (index : Nat)
    (lBound : index < left.length) (rBound : index < right.length)
    (samePrefix : ∀ j (hl : j < left.length) (hr : j < right.length), j < index → left[j] = right[j])
    (leftTrue : left[index] = true) : right[index] = true := by
  induction left generalizing right index with
  | nil => simp at lBound
  | cons a left ih =>
    cases right with
    | nil => simp at rBound
    | cons b right =>
      have length : left.length = right.length := by simpa using sameLength
      rw [bitWord_cons, bitWord_cons, length] at ordered
      cases index with
      | zero =>
        have ha : a = true := leftTrue
        subst a
        cases b
        · simp at ordered
          have bound := bitWord_bound right
          omega
        · rfl
      | succ index =>
        have eq : a = b := samePrefix 0 (by simp) (by simp) (by omega)
        subst b
        have tailOrder : bitWord left ≤ bitWord right := by omega
        have lTail : index < left.length := by simpa using lBound
        have rTail : index < right.length := by simpa using rBound
        refine ih right length tailOrder index lTail rTail ?_ leftTrue
        intro j hl hr before
        exact samePrefix (j+1) (by simp; omega) (by simp; omega) (by omega)

/-- Every nonempty set of natural-valued keys has a least attained key. -/
theorem minimum_nat_key (P : A → Prop) (key : A → Nat) (nonempty : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → key a ≤ key b := by
  classical
  obtain ⟨a, member⟩ := nonempty
  suffices h : ∀ n, ∀ a, key a = n → P a → ∃ a', P a' ∧ ∀ b, P b → key a' ≤ key b from
    h (key a) a rfl member
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a equal member
    by_cases smaller : ∃ b, P b ∧ key b < n
    · obtain ⟨b,present,less⟩ := smaller
      exact ih (key b) less b rfl present
    · exact ⟨a,member,fun b present => by
        by_cases order : key a ≤ key b
        · exact order
        · exact False.elim (smaller ⟨b,present,by omega⟩)⟩

/-- The complete binary adjacency word, in target/source/sign order. -/
noncomputable def adjacencyWord (G : Network (Fin n)) : List Bool := by
  classical
  exact (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    [decide (G.positive j i),decide (G.negative j i)]

def swapVertex [DecidableEq V] (a b i : V) : V := if i = a then b else if i = b then a else i

theorem swapVertex_involutive [DecidableEq V] (a b i : V) :
    swapVertex a b (swapVertex a b i) = i := by
  unfold swapVertex
  by_cases first : i = a
  · subst i
    by_cases equal : b = a <;> simp [equal]
  · by_cases second : i = b
    · subst i
      simp [first]
    · simp [first,second]

def swapRelabel [DecidableEq V] (a b : V) : VertexRelabel V V :=
  ⟨swapVertex a b,swapVertex a b,swapVertex_involutive a b,swapVertex_involutive a b⟩

/-- Swapping two unanchored labels fixes every anchored vertex. -/
theorem swap_preserves_prefix (fixed : Nat) (a b : Fin n) (freeA : fixed ≤ a.val) (freeB : fixed ≤ b.val) :
    ∀ i, i.val < fixed → (swapRelabel a b).forward i = i := by
  intro i before
  have neA : i ≠ a := by intro eq; have h := congrArg Fin.val eq; omega
  have neB : i ≠ b := by intro eq; have h := congrArg Fin.val eq; omega
  simp [swapRelabel, swapVertex, neA, neB]

/-- For two equal-key unanchored vertices, their transposition preserves the
    entire key sequence. -/
theorem equal_key_swap_preserves (G : Network (Fin n)) (fixed : Nat) (a b : Fin n)
    (freeA : fixed ≤ a.val) (freeB : fixed ≤ b.val)
    (equal : anchoredSortKey G fixed a = anchoredSortKey G fixed b) :
    ∀ i, anchoredSortKey (relabelNetwork G (swapRelabel a b)) fixed i = anchoredSortKey G fixed i := by
  intro i
  rw [relabel_anchor_key G fixed (swapRelabel a b) (swap_preserves_prefix fixed a b freeA freeB)]
  change anchoredSortKey G fixed (swapVertex a b i) = anchoredSortKey G fixed i
  by_cases eqA : i = a
  · subst i
    simpa [swapVertex] using equal.symm
  · by_cases eqB : i = b
    · subst i
      simp [swapVertex, eqA, equal]
    · simp [swapVertex, eqA, eqB]

/-- Among admissible networks, choose one whose adjacency word is smallest.
    If admissibility is preserved by equal-key unanchored transpositions,
    every such transposition has a lexicographically no smaller adjacency
    word. This is the additional lex-leader symmetry condition. -/
theorem external_lex_leader_exists (P : Network (Fin n) → Prop) (fixed : Nat)
    (nonempty : ∃ G, P G)
    (stable : ∀ G a b, P G → fixed ≤ a.val → fixed ≤ b.val →
      anchoredSortKey G fixed a = anchoredSortKey G fixed b → P (relabelNetwork G (swapRelabel a b))) :
    ∃ G, P G ∧ ∀ a b, fixed ≤ a.val → fixed ≤ b.val →
      anchoredSortKey G fixed a = anchoredSortKey G fixed b →
      bitWord (adjacencyWord G) ≤ bitWord (adjacencyWord (relabelNetwork G (swapRelabel a b))) := by
  obtain ⟨G, admissible, minimal⟩ := minimum_nat_key P (fun H => bitWord (adjacencyWord H)) nonempty
  exact ⟨G,admissible,fun a b freeA freeB equal => minimal _ (stable G a b admissible freeA freeB equal)⟩

/-- A loopless signed triangle cannot contain an internal delocalizing triple:
    each source has only one possible non-successor, non-self target. -/
theorem triangle_internal_conflict_free (G : Network V) (a b c : V)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (noPositiveLoop : ∀ i, ¬ G.positive i i) (noNegativeLoop : ∀ i, ¬ G.negative i i)
    (disjoint : ∀ j i, G.positive j i → ¬ G.negative j i) :
    ∀ j ∈ [a,b,c], ¬ cycleConflict G [a,b,c] a j := by
  intro j member conflict
  rcases conflict with ⟨⟨first,target,edge,ne,positive⟩, ⟨second,target',edge',ne',negative⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  simp only [walkEdges, List.headD_cons, List.headD_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at edge edge'
  rcases member with eq | eq | eq <;> subst j
  all_goals
    rcases edge with e | e | e <;> rcases edge' with f | f | f <;>
      rcases e with ⟨rfl,rfl⟩ <;> rcases f with ⟨rfl,rfl⟩ <;>
      first | contradiction | exact noPositiveLoop _ positive | exact noNegativeLoop _ negative | exact disjoint _ _ positive negative

/-- A triangle with all negative global edges is internally local when the
    network has disjoint signs and no loops. -/
theorem negative_triangle_internal (G : Network V) (a b c : V)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (edgeAB : G.negative a b) (edgeBC : G.negative b c) (edgeCA : G.negative c a)
    (noPositiveLoop : ∀ i, ¬ G.positive i i) (noNegativeLoop : ∀ i, ¬ G.negative i i)
    (disjoint : ∀ j i, G.positive j i → ¬ G.negative j i) : InternalLocalNegativeCycle G a [a,b,c] := by
  refine ⟨by simp [ab,ac,bc], ?_, triangle_internal_conflict_free G a b c ab ac bc noPositiveLoop noNegativeLoop disjoint⟩
  exact MarkedWalk.neg edgeAB (MarkedWalk.neg edgeBC (MarkedWalk.neg edgeCA (MarkedWalk.nil a)))

/-- The triangle starts and external sources eligible for a distance-one or
    distance-two negative triangle anchor. -/
def EligibleTriangle (G : Network (Fin n)) (distance : Nat)
    (triangle : (Fin n × Fin n × Fin n × Fin n)) : Prop :=
  let a := triangle.1
  let b := triangle.2.1
  let c := triangle.2.2.1
  let source := triangle.2.2.2
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ source ≠ a ∧ source ≠ b ∧ source ≠ c ∧
  G.negative a b ∧ G.negative b c ∧ G.negative c a ∧ G.positive source a ∧
  G.negative source (if distance = 1 then b else c)

/-- Every nonempty eligible triangle class has a representative of minimum
    start-vertex indegree. -/
theorem minimum_triangle_indegree (G : Network (Fin n)) (distance : Nat)
    (nonempty : ∃ t, EligibleTriangle G distance t) :
    ∃ t, EligibleTriangle G distance t ∧ ∀ other, EligibleTriangle G distance other →
      positiveIndegree G t.1 + negativeIndegree G t.1 ≤
        positiveIndegree G other.1 + negativeIndegree G other.1 :=
  minimum_nat_key (EligibleTriangle G distance)
    (fun t => positiveIndegree G t.1 + negativeIndegree G t.1) nonempty

/-- A chosen cycle with positive and negative targets has a canonical
    external source minimizing its signed incidence signature. -/
noncomputable def externalIncidenceWord (G : Network (Fin n)) (cycle : List (Fin n)) (source : Fin n) : List Bool := by
  classical
  exact cycle.flatMap fun j =>
    [decide (G.positive j source), decide (G.negative j source),
      decide (G.positive source j), decide (G.negative source j)]

theorem minimum_external_signature (G : Network (Fin n)) (cycle : List (Fin n)) (p q : Fin n)
    (nonempty : ∃ source, source ∉ cycle ∧ G.positive source p ∧ G.negative source q) :
    ∃ source, source ∉ cycle ∧ G.positive source p ∧ G.negative source q ∧
      ∀ other, other ∉ cycle → G.positive other p → G.negative other q →
      bitWord (externalIncidenceWord G cycle source) ≤ bitWord (externalIncidenceWord G cycle other) := by
  obtain ⟨source,⟨outside,positive,negative⟩,minimum⟩ := minimum_nat_key
    (fun source => source ∉ cycle ∧ G.positive source p ∧ G.negative source q)
    (fun source => bitWord (externalIncidenceWord G cycle source)) nonempty
  exact ⟨source,outside,positive,negative,fun other outside' positive' negative' => minimum other ⟨outside',positive',negative'⟩⟩

#print axioms minimum_triangle_indegree
#print axioms minimum_external_signature
#print axioms negative_triangle_internal
#print axioms external_lex_leader_exists
#print axioms equal_key_swap_preserves
#print axioms bitWord_lex_constraint
#print axioms anchored_key_components
#print axioms anchored_key_order_exists

end AndNet

module

public import DCH.Merger.Machine.BridgeChanged
public import DCH.Merger.Machine.BridgeNative

/-! Clearing the old right guard followed by just the mixed-edge writes
at the splice suffices to restore routing of the entire post-update hull.
The family of installed pairs may be processed in any order. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def incomingWrites (loc : Point→ℕ) (edges : List (Point×Point)) : List Edit :=
  edges.map (fun e => ⟨some (loc e.2),5,.ptr (loc e.1)⟩)

theorem writes_miss (h : Storage) {loc es a} (none_ : ∀ e∈es,loc e.2≠a) :
    read (applyEdits h (incomingWrites loc es)) a 5=read h a 5 := by
  apply edit_frame
  intro ed m
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp m
  exact .inl (fun eq => none_ _ mem (Option.mem_some_iff.mp eq))

theorem writes_hit (h : Storage) {loc es a b} (live : a∈h.keys)
    (exists_ : ∃ e∈es,loc e.2=a) (agree : ∀ e∈es,loc e.2=a → loc e.1=b) :
    read (applyEdits h (incomingWrites loc es)) a 5=some (.ptr b) := by
  induction es generalizing h with
  | nil => simp at exists_
  | cons e es ih =>
    let k := setField h (loc e.2) 5 (.ptr (loc e.1))
    change read (applyEdits k (incomingWrites loc es)) a 5=_
    by_cases tail : ∃ w∈es,loc w.2=a
    · exact ih k (by simpa [k,set_keys] using live) tail (fun w m => agree w (.tail _ m))
    · rw [writes_miss k (fun w m eq => tail ⟨w,m,eq⟩)]
      obtain ⟨w,m,eq⟩ := exists_
      obtain rfl := (List.mem_cons.mp m).resolve_right (fun x => tail ⟨w,x,eq⟩)
      have elm := agree w List.mem_cons_self eq
      simp [k,eq,elm,set_read live]

def resetGuard (h : Storage) (loc : Point→ℕ) (post : List Point) :=
  (Edit.mk (post.head?.map loc) 5 .nil).apply h

def installSparse (h : Storage) (loc : Point→ℕ) (post : List Point) (es : List (Point×Point)) :=
  applyEdits (resetGuard h loc post) (incomingWrites loc es)

def Needed (I J : Inputs) (post : List Point) (z : Point×Point) :=
  z.2∈editedEnds I J post ∧ Adjacent (upperVertices J.points) z.1 z.2 ∧ z.1∉J.side (chooseSide J z.2)

theorem reset_hit (h : Storage) {loc post q} (guard_ : post.head?=some q) (live : loc q∈h.keys) :
    read (resetGuard h loc post) (loc q) 5=some .nil := by simp [resetGuard,guard_,Edit.apply,set_read live]

theorem sparse_incoming {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (cut : I.visible=pre++p::post) (exclusive_ : exclusive (I.replace d p L))
    (was current : Storage) (loc : Point→ℕ) (old : Incoming was I loc)
    (unique : Set.InjOn loc (upperVertices (I.replace d p L).points)) (live : ∀ q∈(I.replace d p L).visible,loc q∈current.keys)
    (kept : ∀ q∈(I.replace d p L).visible,q∉editedEnds I (I.replace d p L) post → read current (loc q) 5=read was (loc q) 5)
    (unmarked : ∀ q∈I.report (I.replace d p L),read current (loc q) 5=some .nil)
    (es : List (Point×Point)) (installed : ∀ e,e∈es ↔ Needed I (I.replace d p L) post e) :
    Incoming (installSparse current loc post es) (I.replace d p L) loc := by
  let J := I.replace d p L
  let h := resetGuard current loc post
  have now : J.visible=pre++I.report J++post := JoinDelete.chain_splice gone legal.union_shrinks
    (fun a ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) cut
  have guard_mem {x} (g : post.head?=some x) : x∈J.visible := now ▸ List.mem_append_right _ (List.mem_of_head? g)
  intro q member
  have qv := mem_upperChain.mp member
  have same {e} (mem : e∈es) (key : loc e.2=loc q) : e.2=q := unique ((installed e).mp mem).2.1.2.1 qv key
  have preserved (no : post.head?≠some q) : read h (loc q) 5=read current (loc q) 5 := by
    apply Edit.read_same
    refine .inl ?_
    intro some_
    obtain ⟨a,ha,id⟩ := Option.mem_map.mp some_
    exact no (unique (mem_upperChain.mp (guard_mem ha)) qv id ▸ ha)
  by_cases hit : ∃ e∈es,loc e.2=loc q
  · obtain ⟨edge,m,key⟩ := hit
    obtain ⟨_,adj,absent⟩ := (installed edge).mp m
    have qeq := same m key
    rw [qeq] at adj absent
    have agree {e} (m : e∈es) (eq : loc e.2=loc q) : e.1=edge.1 := by
      have other := ((installed e).mp m).2.1
      rw [same m eq] at other
      exact Option.some.inj (Publish.previous_unique (p:=q) (a:=some e.1) (b:=some edge.1) upperVertex_x_injective other adj)
    refine ⟨some edge.1,writes_hit h (by simpa [h,resetGuard] using live q member) ⟨edge,m,key⟩ (fun e h key => congrArg loc (agree h key)),?_⟩
    intro a
    constructor
    · intro same;obtain rfl := Option.some.inj same;exact ⟨adj,absent⟩
    · rintro ⟨other,_⟩;exact Publish.previous_unique (p:=q) (a:=some edge.1) (b:=some a) upperVertex_x_injective adj other
  · have miss := writes_miss h (fun e m eq => hit ⟨e,m,eq⟩)
    by_cases affected : q∈editedEnds I J post
    · have zero : read h (loc q) 5=some .nil := by
        by_cases guard_ : post.head?=some q
        · exact reset_hit _ guard_ (live _ member)
        · rw [preserved guard_];exact unmarked _ ((List.mem_append.mp affected).resolve_right (fun m => guard_ (Option.mem_toList.mp m)))
      refine ⟨none,miss.trans zero,?_⟩
      intro a
      simp only [reduceCtorEq,false_iff,not_and]
      intro edge absent;exact hit ⟨(a,q),(installed _).mpr ⟨affected,edge,absent⟩,rfl⟩
    · have no : post.head?≠some q := fun yes => affected (List.mem_append_right _ (Option.mem_toList.mpr yes))
      obtain ⟨v,rd,sem⟩ := retained_incoming legal gone cut exclusive_ old member affected
      exact ⟨v,miss.trans ((preserved no).trans ((kept q member affected).trans rd)),sem⟩

end DCH.Merger.Physical.BridgeCode

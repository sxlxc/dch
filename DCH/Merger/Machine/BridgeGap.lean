module

public import DCH.Merger.Machine.BridgeRequestQueue
public import DCH.Merger.Machine.BridgeNative

/-! A horizontal gap has no crossing event. Read the two facing source
ends and use the rightmost abscissa of the left source as a half-open
separator. The old public guards determine whether its bridge needs
installation. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice Overlay EventLinks
open scoped Classical

/-- The virtual column is used only to decide membership in the edited
interval. No event is added to the physical crossing streams. -/
def gapColumn (a : Point) : Tagged := ⟨a,.rightRay⟩

theorem separated_edge {S T : Finset Point} {a b : Point} (av : a ∈ upperVertices S) (bv : b ∈ upperVertices T)
    (last : ∀ p ∈ S, p.1≤a.1) (first : ∀ p ∈ T, b.1≤p.1) (split : a.1<b.1) :
    ∃! e : Point × Point, Adjacent (upperVertices (S ∪ T : Finset Point)) e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∈ T := by
  obtain ⟨⟨x,xv,hx⟩,y,yv,hy⟩ := vertex_span_of_inputs (Finset.mem_union_left T (upperVertices_subset _ av))
    (Finset.mem_union_right S (upperVertices_subset _ bv))
  obtain ⟨e,⟨edge,lo,hi⟩,only⟩ := union_edge_at_column false (x := a.1) ⟨x,xv,hx⟩ ⟨y,yv,split.trans_le hy⟩
  have left_ := (Finset.mem_union.mp (upperVertices_subset _ edge.1)).resolve_right
    (fun m => (split.trans_le (first _ m)).not_ge lo)
  have right_ := (Finset.mem_union.mp (upperVertices_subset _ edge.2.1)).resolve_left (fun m => hi.not_ge (last _ m))
  exact ⟨e,⟨edge,left_,right_⟩,fun w h => only w ⟨h.1,last _ h.2.1,split.trans_le (first _ h.2.2)⟩⟩

theorem gap_assigned (J : Inputs) (rev : Bool) {a b : Point}
    (last : ∀ p ∈ (J.side rev).toFinset, p.1≤a.1) (first : ∀ p ∈ (J.side (!rev)).toFinset, b.1≤p.1)
    (split : a.1<b.1) {e : Point × Point} (edge : Adjacent (upperVertices J.points) e.1 e.2)
    (left_ : e.1 ∈ (J.side rev).toFinset) (right_ : e.2 ∈ (J.side (!rev)).toFinset) :
    Assigned J (gapColumn a) e := by
  have l := last _ left_
  have r := first _ right_
  have missR : e.1 ∉ (J.side (!rev)).toFinset := fun m => (split.trans_le (first _ m)).not_ge l
  have missL : e.2 ∉ (J.side rev).toFinset := fun m => (split.trans_le r).not_ge (last _ m)
  refine ⟨edge,⟨l,split.trans_le r⟩,?_⟩
  cases rev
  · exact .inl ⟨left_,missR,right_,missL⟩
  · exact .inr ⟨left_,missR,right_,missL⟩

def gapEnds : Code := .seq (load 16 8 42) (load 17 1 43)
def gapTest : Code := .seq (load 42 0 36) (.seq (load 36 0 30) (.seq (getX 43 31)
  (.branch (.less 30 31) (requestGate false) (assign (.clear 18)))))
def gapProbe : Code := .seq gapEnds (.branch (.equal 42 5) (assign (.clear 18))
  (.branch (.equal 43 5) (assign (.clear 18)) gapTest))

theorem endpoint_words {s : Mem} {lh rh} {xs ys : List Cell}
    (left : Thread s.heap lh xs) (right : Thread s.heap rh ys) (lr : s.reg 16=.ptr lh) (rr : s.reg 17=.ptr rh) :
    gapEnds.exec s = some ((s.put 42 (word xs.getLast?)).put 43 (word ys.head?)) := by
  have end_ : nextAt (xs.map Cell.addr).reverse .nil = word xs.getLast? := by
    simp [nextAt,word,Function.comp_def]
  have start_ : nextAt (ys.map Cell.addr) .nil=word ys.head? := by cases ys <;> rfl
  have l : (load 16 8 42 : Code).exec s = some (s.put 42 (word xs.getLast?)) :=
    read_exec lr (left.backward.1.trans (congrArg some end_))
  let u := s.put 42 (word xs.getLast?)
  have r : (load 17 1 43 : Code).exec u = some (u.put 43 (word ys.head?)) :=
    read_exec (s := u) (show u.reg 17=.ptr rh from rr) (right.forward.1.trans (congrArg some start_))
  rw [gapEnds,Script.exec,l,Option.bind_some,r]

theorem probe_empty_action {s : Mem} {lh rh} {xs ys : List Cell} (left : Thread s.heap lh xs) (right : Thread s.heap rh ys)
    (lr : s.reg 16=.ptr lh) (rr : s.reg 17=.ptr rh) (null : s.reg 5=.nil) (empty : xs=[] ∨ ys=[]) :
    ∃ t, gapProbe.exec s=some t ∧ t.heap=s.heap ∧ t.reg 18=.nil ∧ t.reg 5=.nil := by
  let u := (s.put 42 (word xs.getLast?)).put 43 (word ys.head?)
  have read_ : gapEnds.exec s=some u := endpoint_words left right lr rr
  have finish : gapProbe.exec s=some (u.put 18 .nil) := by
    unfold gapProbe
    rw [Script.exec,read_,Option.bind_some]
    rcases empty with e|e
    · simp [Script.exec,Comparison.target,u,e,word,Store.put,null,assign,Atom.exec,Assignment.eval]
    · cases eq : xs.getLast? <;>
        simp [Script.exec,Comparison.target,u,e,eq,word,Store.put,null,assign,Atom.exec,Assignment.eval]
  exact ⟨_,finish,rfl,by simp [Store.put],null⟩

theorem probe_empty {s : Mem} {lh rh} {xs ys : List Cell} (left : Thread s.heap lh xs) (right : Thread s.heap rh ys)
    (lr : s.reg 16=.ptr lh) (rr : s.reg 17=.ptr rh) (null : s.reg 5=.nil) (empty : xs=[] ∨ ys=[]) :
    ∃ t, (gapProbe.code 5).Runs s t gapProbe.cost s.size ∧ t.heap=s.heap ∧ t.reg 18=.nil := by
  obtain ⟨t,act,heap,flag,_⟩ := probe_empty_action left right lr rr null empty
  exact ⟨t,(Script.sound _ 5 act).1,heap,flag⟩

private def stage (s : Mem) (a b : Cell) :=
  ((((((s.put 42 (.ptr a.addr)).put 43 (.ptr b.addr)).put 36 (.ptr a.base)).put 30 (.scalar a.point.1)).put 31 (.ptr b.base)).put 31 (.scalar b.point.1))

private theorem stage_regs (s : Mem) (a b : Cell) (k : Reg) (ea : k≠42) (eb : k≠43) (ev : k≠36)
    (el : k≠30) (er : k≠31) : (stage s a b).reg k=s.reg k := by simp [stage,Store.put,Function.update_of_ne,ea,eb,ev,el,er]

private theorem probe_start {s : Mem} {lh rh} {xs ys : List Cell} (left : Thread s.heap lh xs) (right : Thread s.heap rh ys)
    {a b : Cell} (ea : xs.getLast?=some a) (eb : ys.head?=some b)
    (lr : s.reg 16=.ptr lh) (rr : s.reg 17=.ptr rh) (null : s.reg 5=.nil) :
    gapProbe.exec s = (if a.point.1<b.point.1 then (requestGate false).exec (stage s a b)
      else some ((stage s a b).put 18 .nil)) := by
  let u := (s.put 42 (.ptr a.addr)).put 43 (.ptr b.addr)
  let v := u.put 36 (.ptr a.base)
  let w := v.put 30 (.scalar a.point.1)
  have read_ : gapEnds.exec s=some u := by simpa [word,ea,eb,u] using endpoint_words left right lr rr
  obtain ⟨base,row,lookup,x,_⟩ := SourceSplice.Chain.hasPayload left.cells (List.mem_of_mem_getLast? ea)
  have baseA : (load 42 0 36 : Code).exec u=some v := read_exec (s := u) (show u.reg 42=.ptr a.addr by simp [u,Store.put]) base
  have coordA : (load 36 0 30 : Code).exec v=some w := read_exec (s := v) (show v.reg 36=.ptr a.base by simp [v,Store.put])
    (show read v.heap a.base 0=some (.scalar a.point.1) by simp [v,u,Store.put,FingerTree.Code.read,lookup,x])
  have coordB : (getX 43 31).exec w=some (stage s a b) := getX_exec (s := w) (SourceSplice.Chain.hasPayload right.cells (List.mem_of_mem_head? eb))
    (show w.reg 43=.ptr b.addr by simp [w,v,u,Store.put])
  have xA : (stage s a b).reg 30=.scalar a.point.1 := by simp [stage,Store.put]
  have xB : (stage s a b).reg 31=.scalar b.point.1 := by simp [stage,Store.put]
  unfold gapProbe
  rw [Script.exec,read_,Option.bind_some]
  simp only [Comparison.target,show u.reg 42=.ptr a.addr by simp [u,Store.put],show u.reg 43=.ptr b.addr by simp [u,Store.put],
    show u.reg 5=.nil from null,Script.exec,reduceCtorEq,decide_false,Option.bind_some,ite_false,gapTest,
    baseA,coordA,coordB,xA,xB]
  by_cases split : a.point.1 < b.point.1 <;> simp [split,assign,Script.exec,Atom.exec,Assignment.eval]

/-- The two represented source ends overlap in this orientation. No gap
search is issued. -/
theorem probe_overlap_action {s : Mem} {lh rh} {xs ys : List Cell} (left : Thread s.heap lh xs) (right : Thread s.heap rh ys)
    {a b : Cell} (ea : xs.getLast?=some a) (eb : ys.head?=some b)
    (lr : s.reg 16=.ptr lh) (rr : s.reg 17=.ptr rh) (null : s.reg 5=.nil) (overlap : b.point.1≤a.point.1) :
    ∃ t, gapProbe.exec s=some t ∧ t.heap=s.heap ∧ t.reg 18=.nil ∧ t.reg 5=.nil := by
  have act := probe_start left right ea eb lr rr null
  rw [ite_eq_right overlap.not_gt] at act
  exact ⟨_,act,rfl,by simp [Store.put],null⟩

theorem probe_overlap {s : Mem} {lh rh} {xs ys : List Cell} (left : Thread s.heap lh xs) (right : Thread s.heap rh ys)
    {a b : Cell} (ea : xs.getLast?=some a) (eb : ys.head?=some b)
    (lr : s.reg 16=.ptr lh) (rr : s.reg 17=.ptr rh) (null : s.reg 5=.nil) (overlap : b.point.1≤a.point.1) :
    ∃ t, (gapProbe.code 5).Runs s t gapProbe.cost s.size ∧ t.heap=s.heap ∧ t.reg 18=.nil := by
  obtain ⟨t,act,heap,flag,_⟩ := probe_overlap_action left right ea eb lr rr null overlap
  exact ⟨t,(Script.sound _ 5 act).1,heap,flag⟩

theorem ends_spec {I : Inputs} (rev : Bool) {xs ys : List Cell} {a b : Cell}
    (lp : xs.map Cell.point=UpperChain (I.side rev).toFinset) (rp : ys.map Cell.point=UpperChain (I.side (!rev)).toFinset)
    (ea : xs.getLast?=some a) (eb : ys.head?=some b) :
    (a.point ∈ upperVertices (I.side rev).toFinset ∧ ∀ p ∈ (I.side rev).toFinset, p.1≤a.point.1) ∧
    (b.point ∈ upperVertices (I.side (!rev)).toFinset ∧ ∀ p ∈ (I.side (!rev)).toFinset, b.point.1≤p.1) := by
  have last : Overlay.endpoint (UpperChain (I.side rev).toFinset) false=some a.point := by
    simp [←lp,Overlay.endpoint,List.getLast?_map,ea]
  have first : Overlay.endpoint (UpperChain (I.side (!rev)).toFinset) true=some b.point := by
    simp [←rp,Overlay.endpoint,List.head?_map,eb]
  exact ⟨(endpoint_spec ..).mp last,(endpoint_spec ..).mp first⟩

/-- Starting with the two source headers, the executable test issues a
gap search exactly when its final edge changes the public incoming link.
Both facing shell addresses are available in registers 42 and 43. -/
theorem probe_separated {I : Inputs} {d p L pre post} (legal : LegalReplace I d p L)
    (gone : p ∉ (I.replace d p L).points) (cut : I.visible=pre ++ p :: post) (rev : Bool)
    (s : Mem) {xs ys : List Cell} {a b : Cell} {lh rh} (left : Thread s.heap lh xs) (right : Thread s.heap rh ys)
    (lp : xs.map Cell.point=UpperChain ((I.replace d p L).side rev).toFinset)
    (rp : ys.map Cell.point=UpperChain ((I.replace d p L).side (!rev)).toFinset)
    (ea : xs.getLast?=some a) (eb : ys.head?=some b) (split : a.point.1<b.point.1)
    (lo hi : Option Cell) (lg : lo.map Cell.point=pre.getLast?) (rg : hi.map Cell.point=post.head?)
    (lc : s.reg 1=word lo) (rc : s.reg 3=word hi) (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (lr : s.reg 16=.ptr lh) (rr : s.reg 17=.ptr rh)
    (lv : ∀ c ∈ lo, HasPayload s.heap c) (rv : ∀ c ∈ hi, HasPayload s.heap c) :
    let J := I.replace d p L
    let S := (J.side rev).toFinset
    let T := (J.side (!rev)).toFinset
    ∃ e t, Adjacent (upperVertices J.points) e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∈ T ∧
      (∀ w : Point × Point, Adjacent (upperVertices J.points) w.1 w.2 → w.1 ∈ S → w.2 ∈ T → w=e) ∧
      BridgeEvent S T e.1 e.2 a.point b.point ∧ gapProbe.exec s = some t ∧ t.heap=s.heap ∧
      t.reg 18 = (if Needed I J post e then .ptr a.base else .nil) ∧ t.reg 42=.ptr a.addr ∧ t.reg 43=.ptr b.addr ∧
      ∀ k : Reg, k ≠ 18 → k ≠ 30 → k ≠ 31 → k ≠ 36 → k ≠ 42 → k ≠ 43 → t.reg k=s.reg k := by
  let J := I.replace d p L
  let S := (J.side rev).toFinset
  let T := (J.side (!rev)).toFinset
  have union : S ∪ T = J.points := by cases rev <;> simp [S,T,Inputs.side,Inputs.points,Finset.union_comm]
  obtain ⟨⟨av,maximum⟩,bv,minimum⟩ := ends_spec rev lp rp ea eb
  obtain ⟨e,⟨edge,ls,rt⟩,unique⟩ := separated_edge av bv maximum minimum split
  have realEdge : Adjacent (upperVertices J.points) e.1 e.2 := union ▸ edge
  have assigned := gap_assigned J rev maximum minimum split realEdge ls rt
  let w := stage s a b
  have land : w.reg 36=.ptr a.base := by simp [w,stage,Store.put]
  obtain ⟨_,r,lookup,x,_⟩ := SourceSplice.Chain.hasPayload left.cells (List.mem_of_mem_getLast? ea)
  have column : read w.heap a.base 0=some (.scalar (coord (mirrored (gapColumn a.point).tag) (gapColumn a.point).point.1)) := by
    simp [w,stage,Store.put,FingerTree.Code.read,lookup,x,gapColumn,mirrored,coord]
  obtain ⟨t,gate,heap,flag,held⟩ := requestGate_action legal gone cut assigned w a.base lo hi lg rg land column
    lc rc null zero lv rv
  change (requestGate false).exec w = some t at gate
  have exec := probe_start left right ea eb lr rr null
  rw [ite_eq_left split] at exec
  exact ⟨e,t,realEdge,ls,rt,fun w ev l r => unique w ⟨union ▸ ev,l,r⟩,.gap av bv split maximum minimum,
    exec.trans gate,heap,flag,(held _ (by decide) (by decide) (by decide)).trans (by simp [w,stage,Store.put]),
    (held _ (by decide) (by decide) (by decide)).trans (by simp [w,stage,Store.put]),
    fun k n l r v x y => (held k n l r).trans (stage_regs s a b k x y v l r)⟩

end DCH.Merger.Physical.BridgeCode

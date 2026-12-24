module

public import DCH.Merger.Machine.ReplaceRooms
public import DCH.Merger.Machine.ReplaceLost

/-! Both source passes start at the merger directory. A shared source
coordinate is visited twice and receives exactly one pair of new rows. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Rooms
open PointerMachine FingerTree.Code SourceSplice BridgeCode Capture SharedHandle SharedHandle.Creation SharedHandle.Alignment
open scoped Classical

def fromRoot (d : Bool) : Code := .seq (load 9 (SharedHandle.side d) 36) (load 36 1 36)
def sourceScan (d : Bool) : Routine R F := .seq 5 ((fromRoot d).code 5) (scan d)
def both : Routine R F := .seq 5 (sourceScan false) (sourceScan true)
def selectedCells (A B : List Cell) := A++B.filter (fun q => decide (q.point∉A.map Cell.point))

theorem path_of_links {h loc left shared xs} (links : Links h 1 (xs.map Cell.addr) .nil)
    (backs : ∀ c∈xs,read h c.addr 2=some (.ptr (loc c.point)))
    (live : ∀ c∈xs,loc c.point∈h.keys)
    (ownership : ∀ c∈xs,shared=true → ∃ w,read h (loc c.point) 3=some w ∧ (w=.nil ↔ ¬left c.point)) :
    Path h loc left shared xs := by
  induction xs with
  | nil => trivial
  | cons q qs ih =>
    have hd : nextAt (qs.map Cell.addr) .nil=head qs := by cases qs <;> rfl
    refine ⟨(firstAt_nil qs).symm ▸ hd ▸ links.1,backs _ List.mem_cons_self,live _ List.mem_cons_self,ownership _ List.mem_cons_self,
      ih links.2 (fun v m => backs v (.tail _ m)) (fun v m => live v (.tail _ m)) (fun v m => ownership v (.tail _ m))⟩

theorem path_of_ready {m I dir l r A B es} (s : Ready m I dir l r A B es) (d : Bool) :
    Path m.heap (locate es) (fun p => p∈I.left) d (cells d A B) := by
  have root : Thread m.heap (headers l r d) (cells d A B) := by cases d <;> first | exact s.roots.leftSource | exact s.roots.rightSource
  apply path_of_links root.forward.2
  · intro q hq
    obtain ⟨e,he,oc,_,at_⟩ := s.members hq
    rw [at_];exact (s.refs e he).2.1 d q oc
  · intro q hq
    obtain ⟨_,v⟩ := (s.indexed.refs q.point (List.mem_map_of_mem (Retained.side_in hq))).1
    exact Retained.read_live v.primary
  · intro q hq _
    obtain ⟨e,he,_,pt,at_⟩ := s.members hq
    obtain ⟨_,v⟩ := (s.refs e he).1
    have rd := v.shell false
    rw [at_]
    refine ⟨_,rd,?_⟩
    cases oc : e.group.owners.atSide false with
    | some c =>
      have sideL : es.filterMap (fun f => f.group.owners.atSide false)=A := s.side false
      have inA : c∈A := sideL ▸ List.mem_filterMap.mpr ⟨e,he,oc⟩
      have coord := (v.rows false c oc).1.trans pt.symm
      have member : q.point∈I.left := coord ▸ s.left ▸ List.mem_map_of_mem (f:=Cell.point) inA
      simp [ptr,member]
    | none =>
      have absent : q.point∉I.left := by
        intro present
        obtain ⟨z,hz,id⟩ := List.mem_map.mp (s.left ▸ present)
        obtain ⟨f,hf,got,point,_⟩ := s.members (d:=false) hz
        have eq := List.inj_on_of_nodup_map s.points he hf (pt.symm.trans (id.symm.trans point))
        rw [←eq,oc] at got;contradiction
      simp [ptr,absent]

theorem Path.lifted {h k ids loc left shared xs} (p : Path h loc left shared xs) (al : Publish.Allocated h k ids) : Path k loc left shared xs := by
  induction xs with
  | nil => trivial
  | cons q qs ih =>
    refine ⟨allocated_read al p.1,allocated_read al p.2.1,base_live al p.2.2.1,?_,ih p.2.2.2.2⟩
    intro yes
    obtain ⟨w,rd,h⟩ := p.2.2.2.1 yes
    exact ⟨w,allocated_read al rd,h⟩

theorem from_root (d : Bool) (s : Mem) {dir k xs} (ptr : s.reg 9=.ptr dir)
    (header : read s.heap dir (SharedHandle.side d)=some (.ptr k)) (root : read s.heap k 1=some (head xs)) :
    (fromRoot d).exec s=some ((s.put 36 (.ptr k)).put 36 (head xs)) := by
  have a := read_exec (d:=36) ptr header
  have b := read_exec (s:=s.put 36 (.ptr k)) (d:=36) (b:=36) (show (s.put 36 (.ptr k)).reg 36=.ptr k from rfl) root
  simp only [fromRoot,Script.exec,a,Option.bind_some,b]

theorem source_scan (d : Bool) (s : Mem) (loc : Point→ℕ) (left : Point→Prop) (xs : List Cell)
    {dir k} (ptr : s.reg 9=.ptr dir) (header : read s.heap dir (SharedHandle.side d)=some (.ptr k))
    (root : read s.heap k 1=some (head xs)) (path : Path s.heap loc left d xs) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ t rs,(sourceScan d).Runs s t (22*xs.length+8) (s.size+2*xs.length) ∧ Installed s.heap t.heap rs ∧
      rs.map Pair.handle=(xs.filter (selected d left)).map (fun q => loc q.point) ∧
      ∀ i,¬temporary i → t.reg i=s.reg i := by
  let u := (s.put 36 (.ptr k)).put 36 (head xs)
  obtain ⟨t,rs,run,done_,names,keep⟩ := scan_runs u d loc left xs path rfl nil_ zero
  have all := Routine.seq_runs 5 ((fromRoot d).sound 5 (from_root d s ptr header root)).1 run
  refine ⟨t,rs,all.mono (by change 3+1+(22*xs.length+4)≤_;omega) (by change max s.size (s.size+2*xs.length)≤_;omega),done_,names,?_⟩
  intro i no
  have ne : i≠36 := fun eq => no (by simp [temporary,eq])
  exact (keep i no).trans ((Function.update_of_ne ne ..).trans (Function.update_of_ne ne ..))

theorem both_runs {m I dir l r A B es} (state : Ready m I dir l r A B es)
    (s : Mem) {ids} (al : Publish.Allocated m.heap s.heap ids)
    (ptr : s.reg 9=.ptr dir) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ t rs,both.Runs s t (22*(A.length+B.length)+17) (s.size+2*(A.length+B.length)) ∧
      Installed s.heap t.heap rs ∧ rs.map Pair.handle=(selectedCells A B).map (fun c => locate es c.point) ∧
      ∀ i,¬temporary i → t.reg i=s.reg i := by
  have header (d) := allocated_read al (state.directory.header d)
  have root (d) : read s.heap (headers l r d) 1=some (head (cells d A B)) := by
    have th : Thread m.heap (headers l r d) (cells d A B) := by cases d <;> first | exact state.roots.leftSource | exact state.roots.rightSource
    apply allocated_read al
    have next_ := th.forward.1
    cases h : cells d A B <;> simpa [h,nextAt,head] using next_
  obtain ⟨u,as,first,allocated,a,hold⟩ := source_scan false s (locate es) (fun p => p∈I.left) A ptr (header false) (root false)
    ((path_of_ready state false).lifted al) nil_ zero
  have old {i f w} (f7 : f≠7) (rd : read s.heap i f=some w) := (allocated.read_old (Retained.read_live rd) f (.inr f7)).trans rd
  obtain ⟨t,bs,last,installed,b,keep⟩ := source_scan true u (locate es) (fun p => p∈I.left) B
    ((hold 9 (by unfold temporary;decide)).trans ptr) (old (by decide) (header true)) (old (by decide) (root true))
    (((path_of_ready state true).lifted al).copy allocated) ((hold 5 (by unfold temporary;decide)).trans nil_) ((hold 19 (by unfold temporary;decide)).trans zero)
  have leftAll : selected false (fun p => p∈I.left)=(fun _ => true) := rfl
  have rightOnly : selected true (fun p => p∈I.left)=(fun q => decide (q.point∉A.map Cell.point)) := by
    funext q;by_cases mem : q.point∈I.left <;> simp [selected,state.left,mem]
  simp [leftAll] at a
  rw [rightOnly] at b
  have acount : as.length=A.length := by simpa only [List.length_map] using congrArg List.length a
  have size : u.size=s.size+2*as.length := allocated.size
  have whole := Routine.seq_runs 5 first last
  refine ⟨t,as++bs,whole.mono (by omega) (by omega),allocated.then_ installed,?_,fun i hi => (keep i hi).trans (hold i hi)⟩
  simp only [List.map_append,a,b,selectedCells]

end DCH.Merger.Physical.PaperReplace.Rooms

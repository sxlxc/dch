module

public import DCH.Merger.Machine.BridgeFiniteIndexImage

/-! After ticket restoration, the old event labels contain source edges.
The two old contact rooms still name each other through their source shells.
Follow those links to clear the old endpoint index before FindBridge writes
the replacement rooms. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.EndpointIndex
open PointerMachine FingerTree.Code SourceSplice Capture RayScan Overlay
open scoped Classical

def opposite (g : Bool) (e : Point×Point) := if g then e.2 else e.1
def pivotEnd (g : Bool) (e : Point×Point) := if g then e.1 else e.2

structure Contacts (h : Storage) (loc : Point→ℕ) (room : Point→Bool→ℕ) (g : Bool) (e : Point×Point) (c : Cell) : Prop where
  mate : read h (room (pivotEnd g e) true) 3=some (.ptr (room (pivotEnd g e) false))
  contact : read h (room (pivotEnd g e) g) 2=some (.ptr c.addr)
  back : read h c.addr 2=some (.ptr (loc (opposite g e)))
  other : Room h loc room (opposite g e)
  live : room (pivotEnd g e) false∈h.keys

def unindex (g : Bool) : Code := .seq (load 49 3 68) <|
  .seq (load (if g then 49 else 68) 2 69) <| .seq (load 69 2 69) <|
  .seq (load 69 7 69) <| .seq (load 69 3 69) <|
  .seq (putField (if g then 68 else 69) (incidentField true) 5) (putField (if g then 69 else 68) (incidentField false) 5)

theorem unindex_exec (g : Bool) (s : Mem) (loc : Point→ℕ) (room : Point→Bool→ℕ) (e : Point×Point)
    (id : ℕ) (c : Cell) (old : Contacts s.heap loc room g e c)
    (pivot : s.reg 49=.ptr (room (pivotEnd g e) true)) (nul : s.reg 5=.nil) :
    ∃t,(unindex g).exec s=some t ∧ t.heap=paint false s.heap (entry loc room id e) ∧
      ∀k : Reg,k≠68 → k≠69 → t.reg k=s.reg k := by
  let a := s.put 68 (.ptr (room (pivotEnd g e) false))
  let b := a.put 69 (.ptr c.addr)
  let d := b.put 69 (.ptr (loc (opposite g e)))
  let m := d.put 69 (.ptr (room (opposite g e) true))
  let u := m.put 69 (.ptr (room (opposite g e) false))
  let v : Mem := {u with heap:=setField s.heap (room e.1 false) (incidentField true) .nil}
  let t : Mem := {v with heap:=paint false s.heap (entry loc room id e)}
  have one : (load 49 3 68 : Code).exec s=some a := read_exec pivot old.mate
  have base : a.reg (if g then 49 else 68)=.ptr (room (pivotEnd g e) g) := by cases g;exact rfl;exact pivot
  have two : (load (if g then 49 else 68) 2 69 : Code).exec a=some b := read_exec base old.contact
  have three : (load 69 2 69 : Code).exec b=some d := read_exec rfl old.back
  have four : (load 69 7 69 : Code).exec d=some m := read_exec rfl old.other.first
  have five : (load 69 3 69 : Code).exec m=some u := read_exec rfl old.other.second
  have out : u.reg (if g then 68 else 69)=.ptr (room e.1 false) := by cases g <;> rfl
  have inc : v.reg (if g then 69 else 68)=.ptr (room e.2 false) := by cases g <;> rfl
  have liveL : room e.1 false∈u.heap.keys := by cases g;exact old.other.resident false;exact old.live
  have liveR : room e.2 false∈v.heap.keys := by
    change _∈(setField s.heap _ _ _).keys;rw [set_keys];cases g;exact old.live;exact old.other.resident false
  have six : (putField (if g then 68 else 69) (incidentField true) 5).exec u=some v := by
    simpa only [show u.reg 5=.nil from nul,show u.heap=s.heap from rfl,v] using (putField_exec (s:=u) (b:=if g then 68 else 69) (f:=incidentField true) (v:=5) out liveL)
  have seven : (putField (if g then 69 else 68) (incidentField false) 5).exec v=some t := by
    simpa only [t,v,show u.reg 5=.nil from nul,paint,entry,value,Bool.false_eq_true,ite_false] using (putField_exec (s:=v) (b:=if g then 69 else 68) (f:=incidentField false) (v:=5) inc liveR)
  refine ⟨t,by simp only [unindex,Script.exec,one,two,three,four,five,six,seven,Option.bind_some],rfl,?_⟩
  intro k lk rk;simp [t,v,u,m,d,b,a,Store.put,lk,rk]

end DCH.Merger.Physical.BridgeCode.RepairBatch.EndpointIndex

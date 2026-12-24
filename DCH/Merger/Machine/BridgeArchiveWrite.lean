module

public import DCH.Merger.Machine.BridgeResidentArcs

/-! Record the two incidences of the bridge found by the search. The
two destination rows are found by following the returned contact shells.
The two original facing shells and the opposite contact are stored in
each endpoint's permanent slot. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.Capture
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def Data.paint (r : Data) (h : Storage) (i : ℕ) :=
  setField (setField (setField h i 0 (.ptr r.facing.addr)) i 1 (.ptr r.other.addr)) i 2 (.ptr r.contact.addr)

theorem Data.paint_keys (r : Data) (h : Storage) (i : ℕ) : (r.paint h i).keys=h.keys := by simp [paint,set_keys]

theorem Data.paint_hit (r : Data) {h : Storage} {i : ℕ} (live : i∈h.keys) : (r.atRow i).Stored (r.paint h i) := by
  have one : i∈(setField h i 0 (.ptr r.facing.addr)).keys := by rwa [set_keys]
  have two : i∈(setField (setField h i 0 (.ptr r.facing.addr)) i 1 (.ptr r.other.addr)).keys := by rwa [set_keys]
  constructor <;> simp [paint,Data.atRow,set_read two,set_read one,set_read live]

theorem Data.paint_frame (r : Data) {h : Storage} {i j : ℕ} {f : Fin 9} (live : i∈h.keys)
    (safe : j≠i ∨ (f≠0 ∧ f≠1 ∧ f≠2)) : read (r.paint h i) j f=read h j f := by
  have one : i∈(setField h i 0 (.ptr r.facing.addr)).keys := by rwa [set_keys]
  have two : i∈(setField (setField h i 0 (.ptr r.facing.addr)) i 1 (.ptr r.other.addr)).keys := by rwa [set_keys]
  rcases safe with ne|⟨n0,n1,n2⟩
  · simp [paint,set_read two,set_read one,set_read live,ne]
  · simp [paint,set_read two,set_read one,set_read live,n0,n1,n2]

def write3 (dst a b c : Reg) : Code := .seq (putField dst 0 a) (.seq (putField dst 1 b) (putField dst 2 c))

theorem write_three (s : Mem) (dst a b c : Reg) (i : ℕ) (r : Data) (target : s.reg dst=.ptr i) (live : i∈s.heap.keys)
    (one : s.reg a=.ptr r.facing.addr) (two : s.reg b=.ptr r.other.addr) (three : s.reg c=.ptr r.contact.addr) :
    (write3 dst a b c).exec s=some {s with heap:=r.paint s.heap i} := by
  let u : Mem := {s with heap:=setField s.heap i 0 (s.reg a)}
  let v : Mem := {u with heap:=setField u.heap i 1 (s.reg b)}
  have first : (putField dst 0 a).exec s=some u := putField_exec target live
  have second : (putField dst 1 b).exec u=some v := putField_exec target (by simpa [u,set_keys] using live)
  have third := putField_exec (s:=v) (b:=dst) (f:=2) (v:=c) target (by simpa [v,u,set_keys] using live)
  simp only [write3,Script.exec,first,Option.bind_some,second,third]
  simp [v,u,Data.paint,one,two,three]

def archiveRows : Code := .seq (load 0 2 30) (.seq (load 1 2 31) (.seq (load 30 7 32) (.seq (load 31 7 33) (load 33 3 33))))
def recordBridge : Code := .seq archiveRows (.seq (write3 32 34 35 1) (write3 33 35 34 0))

theorem record_bridge_fields (s : Mem) (a b x y : Cell) (lx ly : ℕ) (rx ry : Bool→ℕ)
    (xShell : s.reg 0=.ptr x.addr) (yShell : s.reg 1=.ptr y.addr)
    (aShell : s.reg 34=.ptr a.addr) (bShell : s.reg 35=.ptr b.addr)
    (backX : read s.heap x.addr 2=some (.ptr lx)) (backY : read s.heap y.addr 2=some (.ptr ly))
    (outX : read s.heap lx 7=some (.ptr (rx true))) (outY : read s.heap ly 7=some (.ptr (ry true)))
    (inY : read s.heap (ry true) 3=some (.ptr (ry false))) (leftLive : rx true∈s.heap.keys) (rightLive : ry false∈s.heap.keys)
    (apart : rx true≠ry false) :
    let l : Data := ⟨a,b,y⟩
    let r : Data := ⟨b,a,x⟩
    ∃ t,recordBridge.exec s=some t ∧ t.heap=r.paint (l.paint s.heap (rx true)) (ry false) ∧
      (l.atRow (rx true)).Stored t.heap ∧ (r.atRow (ry false)).Stored t.heap ∧ t.reg 30=.ptr lx ∧ t.reg 31=.ptr ly ∧ t.reg 2=s.reg 2 := by
  let l : Data := ⟨a,b,y⟩
  let r : Data := ⟨b,a,x⟩
  let u := s.put 30 (.ptr lx)
  let v := u.put 31 (.ptr ly)
  let w := v.put 32 (.ptr (rx true))
  let z := w.put 33 (.ptr (ry true))
  let k := z.put 33 (.ptr (ry false))
  have f : (load 0 2 30 : Code).exec s=some u := read_exec xShell backX
  have g : (load 1 2 31 : Code).exec u=some v := read_exec yShell backY
  have h : (load 30 7 32 : Code).exec v=some w := read_exec rfl outX
  have i : (load 31 7 33 : Code).exec w=some z := read_exec rfl outY
  have j : (load 33 3 33 : Code).exec z=some k := read_exec rfl inY
  have rows : archiveRows.exec s=some k := by simp only [archiveRows,Script.exec,f,Option.bind_some,g,h,i,j]
  let k' : Mem := {k with heap:=l.paint s.heap (rx true)}
  let t : Mem := {k' with heap:=r.paint k'.heap (ry false)}
  have wr : (write3 32 34 35 1).exec k=some k' := write_three k _ _ _ _ _ l rfl leftLive aShell bShell yShell
  have alive : ry false∈k'.heap.keys := by simpa [k',Data.paint_keys] using rightLive
  have wr' : (write3 33 35 34 0).exec k'=some t := write_three k' _ _ _ _ _ r rfl alive bShell aShell xShell
  have hit := l.paint_hit leftLive
  exact ⟨t,by simp only [recordBridge,Script.exec,rows,Option.bind_some,wr,wr'],rfl,
    ⟨(r.paint_frame alive (.inl apart)).trans hit.edit,(r.paint_frame alive (.inl apart)).trans hit.keep,
      (r.paint_frame alive (.inl apart)).trans hit.target⟩,r.paint_hit alive,rfl,rfl,rfl⟩

theorem record_bridge_ports (s : Mem) (a b x y : Cell) (lx ly : ℕ) (rx ry : Bool→ℕ)
    (xShell : s.reg 0=.ptr x.addr) (yShell : s.reg 1=.ptr y.addr)
    (aShell : s.reg 34=.ptr a.addr) (bShell : s.reg 35=.ptr b.addr)
    (backX : read s.heap x.addr 2=some (.ptr lx)) (backY : read s.heap y.addr 2=some (.ptr ly))
    (outX : read s.heap lx 7=some (.ptr (rx true))) (outY : read s.heap ly 7=some (.ptr (ry true)))
    (inY : read s.heap (ry true) 3=some (.ptr (ry false))) (leftLive : rx true∈s.heap.keys) (rightLive : ry false∈s.heap.keys)
    (apart : rx true≠ry false) :
    let l : Data := ⟨a,b,y⟩
    let r : Data := ⟨b,a,x⟩
    ∃ t,recordBridge.exec s=some t ∧ t.heap=r.paint (l.paint s.heap (rx true)) (ry false) ∧
      (l.atRow (rx true)).Stored t.heap ∧ (r.atRow (ry false)).Stored t.heap ∧ t.reg 30=.ptr lx ∧ t.reg 31=.ptr ly := by
  obtain ⟨t,run,heap,left,right,l,r,_⟩ := record_bridge_fields s a b x y lx ly rx ry xShell yShell aShell bShell backX backY outX outY inY leftLive rightLive apart
  exact ⟨t,run,heap,left,right,l,r⟩

theorem record_bridge (s : Mem) (a b x y : Cell) (lx ly : ℕ) (rx ry : Bool→ℕ)
    (xShell : s.reg 0=.ptr x.addr) (yShell : s.reg 1=.ptr y.addr)
    (aShell : s.reg 34=.ptr a.addr) (bShell : s.reg 35=.ptr b.addr)
    (backX : read s.heap x.addr 2=some (.ptr lx)) (backY : read s.heap y.addr 2=some (.ptr ly))
    (outX : read s.heap lx 7=some (.ptr (rx true))) (outY : read s.heap ly 7=some (.ptr (ry true)))
    (inY : read s.heap (ry true) 3=some (.ptr (ry false))) (leftLive : rx true∈s.heap.keys) (rightLive : ry false∈s.heap.keys)
    (apart : rx true≠ry false) :
    let l : Data := ⟨a,b,y⟩
    let r : Data := ⟨b,a,x⟩
    ∃ t,recordBridge.exec s=some t ∧ t.heap=r.paint (l.paint s.heap (rx true)) (ry false) ∧
      (l.atRow (rx true)).Stored t.heap ∧ (r.atRow (ry false)).Stored t.heap := by
  obtain ⟨t,run,heap,left,right,_⟩ := record_bridge_ports s a b x y lx ly rx ry xShell yShell aShell bShell backX backY
    outX outY inY leftLive rightLive apart
  exact ⟨t,run,heap,left,right⟩

end DCH.Merger.Physical.BridgeCode.Capture

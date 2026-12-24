module
public import DCH.Unified.Merger.DisjointCore.Live
public import DCH.Unified.JoinDelete.SubOps
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine DCH.Unified.JoinDelete
open TieBookWrapper (Heap Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

def cutHeadField (d : Bool) : Fin 10 := if d then 7 else 6

def bypassCut (h : Heap) (root : ℕ) (d : Bool) (p q : Option ℕ) : Heap :=
  match p with
  | none => updField h (some root) (cutHeadField d) (optPtr q)
  | some i => updField h (some i) 2 (optPtr q)

def erasedHead (h : Heap) (root : ℕ) (d : Bool) (c : Cut) (p q : Option ℕ) :=
  (updField (bypassCut h root d p q) q 7 (optPtr p)).erase c.addr

def cutIncoming (d : Bool) : Micro :=
  .ifEq 1 3 (.write 9 (cutHeadField d) 2) (.write 1 2 2)

def cutOutgoing : Micro := .ifEq 2 3 .skip (.write 2 7 1)

/-- Register 0 names the cut, register 9 the header. Only 1, 2 and 3 are scratch.
The final free compiles to the machine's release instruction. -/
def unlinkHead (d : Bool) : TieBookWrapper.Code :=
  (Step.seqList [.read 0 7 1,.read 0 2 2,.clear 3,cutIncoming d,cutOutgoing,.free 0]).toRoutine 8
variable {s : Mem} {root : ℕ} {p q : Option ℕ} {c : Cut}

private theorem unlinkHead_runs (d : Bool) (cur : s.reg 0 = .ptr c.addr)
    (top : s.reg 9 = .ptr root) (row : s.heap.lookup c.addr = some (cutRow c (optPtr p) (optPtr q)))
    (header : root ∈ s.heap) (left : ∀ i ∈ p, i ∈ s.heap) (right : ∀ i ∈ q, i ∈ s.heap) :
    ∃ t, (unlinkHead d).Runs s t 13 s.size ∧
      t.heap = erasedHead s.heap root d c p q ∧ t.heap.keys = s.heap.keys.erase c.addr ∧
      c.addr ∉ t.heap ∧ t.reg 9 = s.reg 9 ∧ t.reg 4 = s.reg 4 ∧ t.reg 5 = s.reg 5 := by
  let u := ((s.put 1 (optPtr p)).put 2 (optPtr q)).put 3 .nil
  let g := bypassCut s.heap root d p q
  let y : Mem := ⟨u.reg,g⟩
  let h := updField g q 7 (optPtr p)
  let z : Mem := ⟨u.reg,h⟩
  have one : (cutIncoming d).exec u = some y := by
    unfold y g u
    cases p with
    | none =>
      obtain ⟨r,lk⟩ := Finmap.mem_iff.mp header
      simp +decide [cutIncoming,Step.exec,Store.put,top,bypassCut,updField,lk,optPtr]
    | some i =>
      obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (left i rfl)
      simp +decide [cutIncoming,Step.exec,Store.put,bypassCut,updField,lk,optPtr]
  have keys : g.keys = s.heap.keys := by unfold g bypassCut;cases p <;> simp
  have two : cutOutgoing.exec y = some z := by
    have ptr : y.reg 2 = optPtr q := rfl
    have val : y.reg 1 = optPtr p := rfl
    have nil : y.reg 3 = .nil := rfl
    have eq : y.heap = g := rfl
    unfold z h
    cases q with
    | none => rfl
    | some i =>
      obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (show i ∈ g by
        rw [← Finmap.mem_keys,keys];exact Finmap.mem_keys.mpr (right i rfl))
      simp [cutOutgoing,Step.exec,ptr,val,nil,eq,optPtr,lk,updField];rfl
  have dom : h.keys = s.heap.keys := (updField_keys ..).trans keys
  have mem : c.addr ∈ z.heap := by
    change c.addr ∈ h
    rw [← Finmap.mem_keys,dom];exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some row)
  let t : Mem := ⟨z.reg,z.heap.erase c.addr⟩
  have last : (Step.free 0).exec z = some t := by
    have addr : z.reg 0 = .ptr c.addr := cur
    simp [Step.exec,addr,mem,t]
  have run : (Step.seqList [.read 0 7 1,.read 0 2 2,.clear 3,cutIncoming d,cutOutgoing,.free 0]).exec s =
      some t := by
    have load : (Step.read 0 7 1).exec s = some (s.put 1 (optPtr p)) := by
      simp [Step.exec,cur,row];rfl
    have read : (Step.read 0 2 2).exec (s.put 1 (optPtr p)) =
        some ((s.put 1 (optPtr p)).put 2 (optPtr q)) := by
      simp [Step.exec,Store.put,cur,row];rfl
    simp only [Step.seqList]
    rw [Step.exec,load,Option.bind_some,Step.exec,read,Option.bind_some,Step.exec,Step.exec,
      Option.bind_some]
    change (Step.seq (cutIncoming d) (.seq cutOutgoing (.free 0))).exec u = _
    rw [Step.exec,one,Option.bind_some,Step.exec,two,Option.bind_some,last]
  refine ⟨t,(Step.sound _ _ run).1,rfl,?_,by simp [t],rfl,rfl,rfl⟩
  exact (Finmap.keys_erase ..).trans (congrArg (fun k => k.erase c.addr) dom)

def unlinkedCut (h : Heap) (root : ℕ) (d : Bool) (c : Cut) (p q : Option ℕ) :=
  ((erasedHead h root d c p q).erase c.left.cache).erase c.right.cache

def Cut.eraseKeys (c : Cut) (k : Finset ℕ) :=
  ((k.erase c.addr).erase c.left.cache).erase c.right.cache

def loadPoints : Micro := .seq (.read 0 0 4) (.read 0 1 5)
def freePoints : Micro := .seq (.free 4) (.free 5)

def unlinkAndReleaseCutRoutine (d : Bool) : TieBookWrapper.Code :=
  .seq 8 (loadPoints.toRoutine 8) (.seq 8 (unlinkHead d) (freePoints.toRoutine 8))

theorem unlinkAndReleaseCutRoutine_runs (d : Bool) (cur : s.reg 0 = .ptr c.addr)
    (top : s.reg 9 = .ptr root) (row : s.heap.lookup c.addr = some (cutRow c (optPtr p) (optPtr q)))
    (header : root ∈ s.heap) (left : ∀ i ∈ p, i ∈ s.heap) (right : ∀ i ∈ q, i ∈ s.heap)
    (nd : c.ids.Nodup) (l : c.left.cache ∈ s.heap) (r : c.right.cache ∈ s.heap) :
    ∃ t, (unlinkAndReleaseCutRoutine d).Runs s t 21 s.size ∧
      t.heap = unlinkedCut s.heap root d c p q ∧ t.heap.keys = c.eraseKeys s.heap.keys ∧
      c.addr ∉ t.heap ∧ t.reg 9 = s.reg 9 := by
  let a := (s.put 4 (.ptr c.left.cache)).put 5 (.ptr c.right.cache)
  have load : loadPoints.exec s = some a := by
    simp +decide [loadPoints,Step.exec,Store.put,cur,row,a,cutRow]
  obtain ⟨y,go,hp,keys,_,keep,u,v⟩ := unlinkHead_runs (s:=a) d cur top row header left right
  have x : y.reg 4 = .ptr c.left.cache := u
  have z : y.reg 5 = .ptr c.right.cache := v
  simp [Cut.ids] at nd
  have ml : c.left.cache ∈ y.heap := by
    rw [← Finmap.mem_keys,keys];exact Finset.mem_erase.mpr ⟨Ne.symm nd.1.1,Finmap.mem_keys.mpr l⟩
  have mr : c.right.cache ∈ y.heap.erase c.left.cache := by
    rw [← Finmap.mem_keys,Finmap.keys_erase,keys]
    exact Finset.mem_erase.mpr ⟨Ne.symm nd.2,Finset.mem_erase.mpr ⟨Ne.symm nd.1.2,Finmap.mem_keys.mpr r⟩⟩
  let t : Mem := ⟨y.reg,(y.heap.erase c.left.cache).erase c.right.cache⟩
  have free : freePoints.exec y = some t := by simp [freePoints,Step.exec,x,z,ml,mr,t]
  have sz : y.size ≤ s.size := go.output_size
  exact ⟨t,(Routine.seq_runs 8 (Step.sound _ _ load).1
    (Routine.seq_runs 8 go (Step.sound _ _ free).1)).mono le_rfl
    (max_le le_rfl (max_le le_rfl sz)),by simp [t,hp,unlinkedCut,a,Store.put],
    by simp only [t,Finmap.keys_erase,keys,Cut.eraseKeys,a,Store.put],by simp [t,hp,erasedHead],keep⟩

end DCH.Unified.Merger.DisjointCore

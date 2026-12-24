module

public import DCH.Machine.RegisterBank
public import DCH.Merger.Machine.ReplaceLost
public import DCH.Merger.Machine.PendingSource
import Mathlib.Tactic

/-! Adapt the direct source-splice fragment to the paper's 192-register
entry. Copy the four public and source guards to private registers. The
source shell's backlink names the union locator, whose parent names the
source directory. Saved crossing and bypass ports stay in the caller bank. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation SharedHandle.Register
open BridgeCode TwoSource
open scoped Classical

def spliceOnly (d : Bool) := (Discovery.disjointProgram d).seq (spliceF d)
def sourceCall (d : Bool) : Routine 10 9 := ⟨_,(spliceOnly d).first,(spliceOnly d).code⟩

def saveSource : Code :=
  .seq (assignments [.copy 1 176,.copy 3 177,.copy 7 178,.copy 8 179,.copy 29 1]) <|
    .seq (load 0 2 0) (load 0 8 9)

def restoreSource : Code :=
  .seq (assignments [.copy 176 1,.copy 177 3,.copy 178 7,.copy 179 8,.clear 2,.clear 5,.constant 0 19]) <|
    .seq (load 9 (SharedHandle.side false) 16) (load 9 (SharedHandle.side true) 17)

def callSource (d : Bool) : Routine R F :=
  .seq 5 (saveSource.code 5) (.seq 5 ((sourceCall d).bank 182) (restoreSource.code 5))

def spliceEntry (d : Bool) : Routine R F := .seq 5 (startRemove d) (callSource d)

def sourceTime (n : ℕ) := saveSource.cost+1+(29*n+60+1+restoreSource.cost)
def entryTime (d : Bool) (n : ℕ) := 22+Capture.removeCost d+1+sourceTime n

def Narrow (s : Mem) : Memory := ⟨s.base (R:=10) (K:=182) |>.reg,s.heap⟩

def beforeCall (s : Mem) (h dir : ℕ) :=
  s.put 176 (s.reg 1) |>.put 177 (s.reg 3) |>.put 178 (s.reg 7) |>.put 179 (s.reg 8) |>.put 1 (s.reg 29) |>.put 0 (.ptr h) |>.put 9 (.ptr dir)

private theorem save_exec (s : Mem) {z h dir : ℕ} (old : s.reg 0=.ptr z) (back : read s.heap z 2=some (.ptr h))
    (parent : read s.heap h 8=some (.ptr dir)) : saveSource.exec s=some (beforeCall s h dir) := by
  let b := ((((s.put 176 (s.reg 1)).put 177 (s.reg 3)).put 178 (s.reg 7)).put 179 (s.reg 8)).put 1 (s.reg 29)
  have save : (assignments [.copy 1 176,.copy 3 177,.copy 7 178,.copy 8 179,.copy 29 1]).exec s=some b := rfl
  have a : (load 0 2 0).exec b=some (b.put 0 (.ptr h)) := read_exec (by change s.reg 0=_;exact old) back
  have c : (load 0 8 9).exec (b.put 0 (.ptr h))=some (beforeCall s h dir) := read_exec rfl parent
  simp only [saveSource,Script.exec,save,Option.bind_some,a,c]

def afterCall (s : Mem) (l r : ℕ) :=
  s.put 1 (s.reg 176) |>.put 3 (s.reg 177) |>.put 7 (s.reg 178) |>.put 8 (s.reg 179) |>.put 2 .nil |>.put 5 .nil |>.put 19 (.scalar 0) |>.put 16 (.ptr l) |>.put 17 (.ptr r)

private theorem restore_exec (s : Mem) {dir l r} (parent : s.reg 9=.ptr dir)
    (left : read s.heap dir (SharedHandle.side false)=some (.ptr l)) (right : read s.heap dir (SharedHandle.side true)=some (.ptr r)) :
    restoreSource.exec s=some (afterCall s l r) := by
  let b := ((((((s.put 1 (s.reg 176)).put 3 (s.reg 177)).put 7 (s.reg 178)).put 8 (s.reg 179)).put 2 .nil).put 5 .nil).put 19 (.scalar 0)
  have restore : (assignments [.copy 176 1,.copy 177 3,.copy 178 7,.copy 179 8,.clear 2,.clear 5,.constant 0 19]).exec s=some b := rfl
  have a : (load 9 (SharedHandle.side false) 16).exec b=some (b.put 16 (.ptr l)) :=
    read_exec (by change s.reg 9=_;exact parent) left
  have c : (load 9 (SharedHandle.side true) 17).exec (b.put 16 (.ptr l))=some (afterCall s l r) :=
    read_exec (by change s.reg 9=_;exact parent) right
  simp only [restoreSource,Script.exec,restore,Option.bind_some,a,c]

structure Ports (s out : Mem) (l r : ℕ) : Prop where
  guards : out.reg 1=s.reg 1 ∧ out.reg 3=s.reg 3 ∧ out.reg 7=s.reg 7 ∧ out.reg 8=s.reg 8
  roots : out.reg 16=.ptr l ∧ out.reg 17=.ptr r
  returnPort : out.reg 2=.nil ∧ out.reg 5=.nil ∧ out.reg 19=.scalar 0
  lost : out.reg 50=s.reg 50 ∧ out.reg 51=s.reg 51
  banks : ∀g f,out.reg (headReg g f)=s.reg (headReg g f)
  packet : out.reg 29=s.reg 29
  oldRoom : out.reg 49=s.reg 49
  oldSlots : ∀g,out.reg (Capture.reg g)=s.reg (Capture.reg g)

private theorem bank_ports (s : Mem) (h dir l r : ℕ) (n : Memory) :
    Ports s (afterCall ((⟨n.regs,n.heap⟩ : Store 10 9).extend ((beforeCall s h dir).extra (R:=10) (K:=182))) l r) l r := by
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,?_,rfl,rfl,?_⟩
  · intro g f;cases g <;> cases f <;> rfl
  · intro g;cases g <;> rfl

theorem source_from {base : Memory} (s : Mem) {I dir l r A B es d p L xs pkt z}
    (data : Native.OpenInput base (Narrow (beforeCall s (locate es p) dir)) xs pkt I dir l r A B es d p L)
    (legal : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point)
    (away : p∉I.side (!d)) {n u v : Memory} {ids old_ pre post} {allocations : ℕ}
    (go : (spliceOnly d).Runs (Narrow (beforeCall s (locate es p) dir)) v (29*xs.length+60) (s.size+allocations))
    (rem : Removal data old_ pre post u v n ids (Discovery.disjointProgram d))
    (old : s.reg 0=.ptr z) (back : read s.heap z 2=some (.ptr (locate es p)))
    (parent : read s.heap (locate es p) 8=some (.ptr dir)) :
    ∃ out, (callSource d).Runs s out (sourceTime xs.length) (s.size+allocations) ∧
      out.heap=v.heap ∧ Extends n.heap out.heap ∧ out.reg 0=.ptr (locate es p) ∧ Ports s out l r := by
  let b := beforeCall s (locate es p) dir
  let large := (⟨v.regs,v.heap⟩ : Store 10 9).extend (b.extra (R:=10) (K:=182))
  have first := (saveSource.sound 5 (save_exec s old back parent)).1
  have small : (sourceCall d).Runs (b.base (R:=10) (K:=182)) ⟨v.regs,v.heap⟩ (29*xs.length+60) (s.size+allocations) :=
    ⟨(spliceOnly d).last,(spliceOnly d).halt,go⟩
  have middle : ((sourceCall d).bank 182).Runs b large (29*xs.length+60) (s.size+allocations) := by
    simpa only [Store.extend_base] using (sourceCall d).bank_runs (b.extra (R:=10) (K:=182)) small
  have ctx : RemovalModel.Context d base (Narrow b) u I dir l r A B es pre old_ post xs ids pkt := by
    obtain ⟨part,pt,reg,_⟩ := rem;subst p;obtain rfl := data.source.symm
    exact ⟨data,part,legal,gone,reg.output⟩
  have st : Transition d base (Narrow b) u v n I dir l r A B es pre old_ post xs ids pkt :=
    by
    obtain rfl := rem.point;exact ⟨ctx,rem.spliced,rem.heap,rem.root,rem.clear⟩
  have none_ : Retained.opposite d A B old_=none := by
    cases h : Retained.opposite d A B old_ with
    | none => rfl
    | some y =>
      have mem : y∈cells (!d) A B := List.mem_of_find?_eq_some h
      have pt : y.point=old_.point := of_decide_eq_true (List.find?_some (p:=fun q : Cell => decide (q.point=old_.point)) h)
      have opp := data.ready.side_points (!d) ▸ List.mem_map_of_mem (f:=Cell.point) mem
      rw [pt,rem.point] at opp
      exact (away opp).elim
  have ext : Extends n.heap v.heap := by rw [rem.heap,none_];exact kept_extends v.heap d (locate es p) old_
  have rootV : large.reg 9=.ptr dir := rem.spliced.directory.trans rem.registered.output.directory
  have last := (restoreSource.sound 5 (restore_exec large rootV
    (Extends.read ext (st.directory.header false)) (Extends.read ext (st.directory.header true)))).1
  have size : v.heap.keys.card≤s.size+allocations := go.last_size
  have run := Routine.seq_runs 5 first (Routine.seq_runs 5 middle last)
  refine ⟨_,run.mono le_rfl ?_,rfl,ext,(show large.reg 0=.ptr (locate es p) from rem.spliced.handle),bank_ports s _ _ _ _ v⟩
  change max s.size (max (s.size+allocations) v.heap.keys.card)≤_
  omega

theorem source_runs {base : Memory} (s : Mem) {I dir l r A B es d p L xs pkt z}
    (data : Native.OpenInput base (Narrow (beforeCall s (locate es p) dir)) xs pkt I dir l r A B es d p L)
    (legal : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point)
    (nil_ : ∀q∈xs,read s.heap q.addr 5=some .nil)
    (absent : ∀q∈xs,q.point∉I.side (!d)) (exclusive_ : exclusive I)
    (old : s.reg 0=.ptr z) (back : read s.heap z 2=some (.ptr (locate es p)))
    (parent : read s.heap (locate es p) 8=some (.ptr dir)) :
    ∃ out n u v ids old_ pre post, (callSource d).Runs s out (sourceTime xs.length) (s.size+xs.length) ∧
      out.heap=v.heap ∧ Extends n.heap out.heap ∧ out.reg 0=.ptr (locate es p) ∧ Ports s out l r ∧ Removal data old_ pre post u v n ids (Discovery.disjointProgram d) := by
  obtain ⟨n,u,v,ids,old_,pre,post,go,rem⟩ := splice_exclusive data legal gone nil_ absent
  have away : p∉I.side (!d) := by
    intro m
    cases d
    · exact Finset.disjoint_left.mp exclusive_ (List.mem_toFinset.mpr legal.present) (List.mem_toFinset.mpr m)
    · exact Finset.disjoint_left.mp exclusive_ (List.mem_toFinset.mpr m) (List.mem_toFinset.mpr legal.present)
  obtain ⟨w,run,heap,ext,arg,ports⟩ := source_from s data legal gone away go rem old back parent
  exact ⟨w,n,u,v,ids,old_,pre,post,run,heap,ext,arg,ports,rem⟩

end DCH.Merger.Physical.PaperReplace

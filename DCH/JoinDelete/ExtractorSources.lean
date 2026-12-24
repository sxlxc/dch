module

public import DCH.JoinDelete.ExtractorGate
import Mathlib.Tactic

/-! Make private operand spines for a recreated merger. The permanent
forest occurrence stores its owning node in field two, while the merger
uses that field for a backlink to its own handle. Copying the two spines
keeps both layouts valid and shares only the coordinate-bearing bases. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorSources
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Mem Code)
open Merger.Publish (Allocated)
open scoped Classical

def leftArgs : Code := ops [.read 15 2 13,.assignment (.copy 12 9),.assignment (.clear 1)]
def rightArgs : Code := ops [.assignment (.copy 0 14),.assignment (.copy 13 9),.assignment (.clear 1)]
def pair : Code := ops [.assignment (.copy 0 1),.assignment (.copy 14 0),.assignment (.clear 13)]

def programWith (setup : Code) : Routine 16 9 := .seq 0 (setup.code 0) (.seq 0 (PacketCopy.program.bank 6)
  (.seq 0 (rightArgs.code 0) (.seq 0 (PacketCopy.program.bank 6) (pair.code 0))))

def program := programWith leftArgs

private theorem copy (m : Mem) (d : Directory) {node xs S} (hull : JoinVisibility.HullList d m.heap S xs)
    (th : Thread m.heap node xs) (at_ : m.reg 9=.ptr node) (stop : m.reg 1=.nil) :
    ∃ n ys,(PacketCopy.program.bank 6).Runs m n (8*xs.length+6) (m.size+xs.length) ∧
      Allocated m.heap n.heap (ys.map Cell.addr) ∧ JoinVisibility.HullList d n.heap S ys ∧ n.reg 0=head ys ∧
      ∀ j : Fin 16,10≤j.val → n.reg j=m.reg j := by
  obtain ⟨n,out,go,allocated,hd,chain,pts,bases⟩ := PacketCopy.program_runs (Store.base (K:=6) m) xs node .nil
    at_ stop th.backward (by simp) (fun c hc => Chain.hasPayload th.cells hc)
  let z := n.extend (Store.extra (R:=10) (K:=6) m)
  have bank := PacketCopy.program.bank_runs (Store.extra (R:=10) (K:=6) m) go
  rw [Store.extend_base] at bank
  have bs : out.map Cell.base=out.map (d.base ∘ Cell.point) := by
    rw [bases,←List.map_map,pts,List.map_map];exact List.map_congr_left hull.handles
  refine ⟨z,out,bank,allocated,⟨chain,pts.trans hull.points,(List.map_eq_map_iff.mp bs)⟩,hd,?_⟩
  intro j hj
  fin_cases j <;> first | exact False.elim (of_decide_eq_false (by decide) hj) | rfl

/-- All original records survive exactly. The second allocation also
protects the first operand from aliasing, regardless of how the two
original forest levels shared bases. -/
structure Copies (h k : Storage) (xs ys : List Cell) : Prop where
  stage : ∃ u,Allocated h u (xs.map Cell.addr) ∧ Allocated u k (ys.map Cell.addr)

theorem Copies.extends {h k xs ys} (owns : Copies h k xs ys) : Extends h k := by
  obtain ⟨u,a,b⟩ := owns.stage
  exact fun _ _ lookup => b.lookup (a.lookup lookup)

private theorem allocated_fresh {h k ids} (own : Allocated h k ids) : ∀ i∈ids,i∉h.keys := by
  induction own with
  | nil => simp
  | @push u ids pre i row fresh ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · intro exists_
      obtain ⟨r,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp exists_))
      exact fresh (Finmap.mem_of_lookup_eq_some (pre.lookup lk))
    · exact ih _ mem

theorem Copies.fresh {h k xs ys} (owns : Copies h k xs ys) :
    (SharedHandle.Alignment.addresses xs ys).Nodup ∧ ∀ i∈SharedHandle.Alignment.addresses xs ys,i∉h.keys := by
  obtain ⟨u,a,b⟩ := owns.stage
  simp only [SharedHandle.Alignment.addresses,List.map_append,List.nodup_append]
  refine ⟨⟨a.nodup,b.nodup,fun i hi j hj eq => allocated_fresh b j hj (eq ▸ a.listed i hi)⟩,?_⟩
  intro i hi
  rcases List.mem_append.mp hi with left|right
  · exact allocated_fresh a _ left
  · intro old
    obtain ⟨r,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp old))
    exact allocated_fresh b _ right (Finmap.mem_of_lookup_eq_some (a.lookup lk))

theorem copy_pair (setup : Code) (m : Mem) (d : Directory) {node parent S T} (left outer : List Cell)
    (lhs : Thread m.heap node left) (rhs : Thread m.heap parent outer)
    (inner : JoinVisibility.HullList d m.heap S left) (hull : JoinVisibility.HullList d m.heap T outer)
    (child : m.reg 12=.ptr node) (time : setup.cost≤6)
    (init : setup.exec m=some (((m.put 13 (.ptr parent)).put 9 (.ptr node)).put 1 .nil)) :
    ∃ n A B,(programWith setup).Runs m n (8*(left.length+outer.length)+34) (m.size+left.length+outer.length) ∧
      Copies m.heap n.heap A B ∧ JoinVisibility.HullList d n.heap S A ∧ JoinVisibility.HullList d n.heap T B ∧
      n.reg 0=head A ∧ n.reg 1=head B ∧ n.reg 11=m.reg 11 ∧ n.reg 12=.ptr node ∧ n.reg 13=.nil ∧ n.reg 15=m.reg 15 := by
  let u := ((m.put 13 (.ptr parent)).put 9 (.ptr node)).put 1 .nil
  obtain ⟨k,A,first,freshA,hA,start,saved⟩ := copy u d inner lhs (by simp [u,Store.put,Function.update]) (by simp [u,Store.put])
  let v := ((k.put 14 (head A)).put 9 (.ptr parent)).put 1 .nil
  have parent_ : k.reg 13=.ptr parent := (saved 13 (by decide)).trans (by simp [u,Store.put,Function.update])
  have next : rightArgs.exec k=some v := by simp [rightArgs,ops,Script.exec,Atom.exec,Assignment.eval,start,parent_,v,Store.put,Function.update]
  have ext : Extends m.heap v.heap := fun _ _ h => freshA.lookup h
  obtain ⟨z,B,second,freshB,hB,right,keep⟩ := copy v d ⟨ext.chain hull.chain,hull.points,hull.handles⟩
    (rhs.extend ext) (by simp [v,Store.put,Function.update]) (by simp [v,Store.put])
  let n := ((z.put 1 (head B)).put 0 (head A)).put 13 .nil
  have stash : z.reg 14=head A := (keep 14 (by decide)).trans (by simp [v,Store.put,Function.update])
  have args : pair.exec z=some n := by simp [pair,ops,Script.exec,Atom.exec,Assignment.eval,right,stash,n,Store.put,Function.update]
  have go := Routine.seq_runs 0 (setup.sound 0 init).1 (Routine.seq_runs 0 first (Routine.seq_runs 0 (rightArgs.sound 0 next).1
    (Routine.seq_runs 0 second (pair.sound 0 args).1)))
  have vSize : v.size≤m.size+left.length := first.output_size
  have zSize := second.output_size
  have ext' : Extends k.heap n.heap := fun _ _ h => freshB.lookup h
  refine ⟨n,A,B,go.mono ?_ ?_,⟨k.heap,freshA,freshB⟩,⟨ext'.chain hA.chain,hA.points,hA.handles⟩,hB,
    by simp [n,Store.put,Function.update],by simp [n,Store.put,Function.update],
    (keep 11 (by decide)).trans (saved 11 (by decide)),(keep 12 (by decide)).trans ((saved 12 (by decide)).trans child),
    by simp [n,Store.put],(keep 15 (by decide)).trans (saved 15 (by decide))⟩
  · change setup.cost+1+(8*left.length+6+1+(6+1+(8*outer.length+6+1+6)))≤_;omega
  · change max m.size (max (m.size+left.length) (max v.size (max (v.size+outer.length) z.size)))≤_;omega

theorem program_runs (m : Mem) (d : Directory) {node parent S T} (left outer : List Cell) {c tail}
    (lhs : Thread m.heap node left) (rhs : Thread m.heap parent outer)
    (inner : JoinVisibility.HullList d m.heap S left) (hull : JoinVisibility.HullList d m.heap T outer)
    (hd : outer=c::tail) (owner : FingerTree.Code.read m.heap c.addr 2=some (.ptr parent))
    (child : m.reg 12=.ptr node) (cur : m.reg 15=head outer) :
    ∃ n A B,program.Runs m n (8*(left.length+outer.length)+34) (m.size+left.length+outer.length) ∧
      Copies m.heap n.heap A B ∧ JoinVisibility.HullList d n.heap S A ∧ JoinVisibility.HullList d n.heap T B ∧
      n.reg 0=head A ∧ n.reg 1=head B ∧ n.reg 11=m.reg 11 ∧ n.reg 12=.ptr node ∧ n.reg 13=.nil ∧ n.reg 15=head outer := by
  obtain ⟨row,lk,field⟩ := fetch owner
  let u := ((m.put 13 (.ptr parent)).put 9 (.ptr node)).put 1 .nil
  have init : leftArgs.exec m=some u := by simp [leftArgs,ops,Script.exec,Atom.exec,Assignment.eval,cur,hd,head,lk,field,child,u,Store.put,Function.update]
  exact copy_pair leftArgs m d left outer lhs rhs inner hull child (by decide) init |>.imp fun _ h => by
    obtain ⟨A,B,run,pre,a,b,x,y,r11,r12,r13,r15⟩ := h
    exact ⟨A,B,run,pre,a,b,x,y,r11,r12,r13,r15.trans cur⟩

def createWith (setup : Code) : Routine 16 9 := .seq 0 (programWith setup) (ExtractorMove.create.bank 6)

def create := createWith leftArgs

/-- Creation owns the copied source spines. The pre-existing heap, including
both permanent forest levels and their ancestors, embeds unchanged into the
retained result. The published output is separate from that entire heap. -/
theorem create_pair (setup : Code) (m : Mem) (d : Directory) {node parent S T} (left outer : List Cell)
    (lhs : Thread m.heap node left) (rhs : Thread m.heap parent outer)
    (inner : JoinVisibility.HullList d m.heap S left) (hull : JoinVisibility.HullList d m.heap T outer)
    (child : m.reg 12=.ptr node) (setupTime : setup.cost≤6)
    (init : setup.exec m=some (((m.put 13 (.ptr parent)).put 9 (.ptr node)).put 1 .nil)) :
    ∃ (n : Mem) (retained : Memory) (A B out : List Cell) (dir l r : ℕ) (es : List SharedHandle.Alignment.Item),
      (createWith setup).Runs m n (127*(left.length+outer.length)+134) (m.size+3*(left.length+outer.length)+3) ∧
      Extends m.heap retained.heap ∧ Extends retained.heap n.heap ∧
      SharedHandle.Creation.Ready retained (inputsAt false S T) dir l r A B es ∧
      n.reg 0=head out ∧ JoinVisibility.HullList d n.heap (S∪T) out ∧
      LocatorPublication.Published n.heap (SharedHandle.Alignment.locate es) out ∧
      (∀ i∈out.map Cell.addr,i∉retained.heap.keys) ∧ (∀ i∉out.map Cell.addr,n.heap.lookup i=retained.heap.lookup i) ∧
      (∀ i∈SharedHandle.Alignment.addresses A B,i∉m.heap.keys) ∧
      (∀ i∈[dir,l,r]++es.map SharedHandle.Alignment.Item.addr,i∉m.heap.keys) ∧
      MergerOutput.Created retained (inputsAt false S T) (SharedHandle.Alignment.locate es) A B ∧
      n.reg 11=m.reg 11 ∧ n.reg 12=.ptr node ∧ n.reg 15=m.reg 15 ∧ n.reg 9=.ptr dir ∧
      (∀c∈A++B,c.base=d.base c.point) ∧
      (∀q∈(inputsAt false S T).points,q∉(inputsAt false S T).visible →
        FingerTree.Code.read retained.heap (SharedHandle.Alignment.locate es q) 5=some .nil) := by
  obtain ⟨k,A,B,copy_,fresh,left_,outer_,argL,argR,own,innerNode,_,head_⟩ := copy_pair setup m d left outer lhs rhs inner hull child setupTime init
  let start : Memory := ⟨(Store.base (K:=6) k).reg,k.heap⟩
  obtain ⟨z,out,retained,dir,l,r,es,call,time,space,ready,ext,result,level,handles,kept,_,core,receipt,atDir,hidden,separate,exact_⟩ :=
    MergerOutput.create_chain_framed start d S T A B left_ outer_ argL argR fresh.fresh.1
  let resultStore : ExtractorMove.Local := ⟨z.regs,z.heap⟩
  let n := resultStore.extend (Store.extra (R:=10) (K:=6) k)
  have engine : ExtractorMove.create.Runs (Store.base (K:=6) k) resultStore call.time call.space :=
    ⟨MergerOutput.finish,call.halted,Merger.Physical.Branch.trace_call call⟩
  have go := ExtractorMove.create.bank_runs (Store.extra (R:=10) (K:=6) k) engine
  rw [Store.extend_base] at go
  have sameL : A.length=left.length := by simpa using congrArg List.length (left_.points.trans inner.points.symm)
  have sameR : B.length=outer.length := by simpa using congrArg List.length (outer_.points.trans hull.points.symm)
  have old : Extends m.heap retained.heap := by
    intro i row lk
    exact kept i row (fresh.extends i row lk) (fun included => fresh.fresh.2 i included (Finmap.mem_of_lookup_eq_some lk))
  refine ⟨n,retained,A,B,out,dir,l,r,es,(Routine.seq_runs 0 copy_ go).mono ?_ ?_,old,ext,ready,result,level,handles,
    separate,exact_,fresh.fresh.2,?core,receipt,own,innerNode,head_,atDir,
    fun c h => (List.mem_append.mp h).elim (left_.handles c) (outer_.handles c),hidden⟩
  case core =>
    intro i hi oldMem
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp oldMem))
    exact core _ hi (Finmap.mem_of_lookup_eq_some (fresh.extends _ _ lk))
  · omega
  · have size := copy_.output_size
    change call.space≤k.size+2*(A.length+B.length)+3 at space
    omega

theorem create_runs (m : Mem) (d : Directory) {node parent S T} (left outer : List Cell) {c tail}
    (lhs : Thread m.heap node left) (rhs : Thread m.heap parent outer)
    (inner : JoinVisibility.HullList d m.heap S left) (hull : JoinVisibility.HullList d m.heap T outer)
    (hd : outer=c::tail) (owner : FingerTree.Code.read m.heap c.addr 2=some (.ptr parent))
    (child : m.reg 12=.ptr node) (cur : m.reg 15=head outer) :
    ∃ (n : Mem) (retained : Memory) (A B out : List Cell) (dir l r : ℕ) (es : List SharedHandle.Alignment.Item),
      create.Runs m n (127*(left.length+outer.length)+134) (m.size+3*(left.length+outer.length)+3) ∧
      Extends m.heap retained.heap ∧ Extends retained.heap n.heap ∧
      SharedHandle.Creation.Ready retained (inputsAt false S T) dir l r A B es ∧
      n.reg 0=head out ∧ JoinVisibility.HullList d n.heap (S∪T) out ∧
      LocatorPublication.Published n.heap (SharedHandle.Alignment.locate es) out ∧
      (∀ i∈out.map Cell.addr,i∉retained.heap.keys) ∧ (∀ i∉out.map Cell.addr,n.heap.lookup i=retained.heap.lookup i) ∧
      (∀ i∈SharedHandle.Alignment.addresses A B,i∉m.heap.keys) ∧
      (∀ i∈[dir,l,r]++es.map SharedHandle.Alignment.Item.addr,i∉m.heap.keys) ∧
      MergerOutput.Created retained (inputsAt false S T) (SharedHandle.Alignment.locate es) A B ∧
      n.reg 11=m.reg 11 ∧ n.reg 12=.ptr node ∧ n.reg 15=head outer := by
  obtain ⟨row,lk,field⟩ := fetch owner
  let u := ((m.put 13 (.ptr parent)).put 9 (.ptr node)).put 1 .nil
  have init : leftArgs.exec m=some u := by simp [leftArgs,ops,Script.exec,Atom.exec,Assignment.eval,cur,hd,head,lk,field,child,u,Store.put,Function.update]
  obtain ⟨n,retained,A,B,out,dir,l,r,es,run,old,ext,ready,result,level,handles,separate,exact_,fresh,core,receipt,own,where_,last,_⟩ :=
    create_pair leftArgs m d left outer lhs rhs inner hull child (by decide) init
  exact ⟨n,retained,A,B,out,dir,l,r,es,run,old,ext,ready,result,level,handles,separate,exact_,fresh,core,receipt,own,where_,last.trans cur⟩

end DCH.JoinDelete.Physical.ExtractorSources

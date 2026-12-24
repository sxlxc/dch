module

public import DCH.JoinDelete.ForkLeaf
public import DCH.Merger.Machine.Publish
import Mathlib.Tactic

/-! Copy just the affected interval for the caller's Replace. The parent
merger owns its source shells, while the child retains its own mutable
hull occurrences. Both copies refer to the same stable point bases. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.PacketCopy
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger.Physical SourceSplice
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

def blocks (b : Fin 5) : Block (Fin 5) := match b.val with
  | 0 => ⟨[.clear 2,.read 9 8 0],.go 1⟩
  | 1 => ⟨[],.equal 0 1 3 2⟩
  | 2 => ⟨[.read 0 0 4,.allocate 6,.put ⟨6,0,4⟩,.put ⟨6,1,2⟩,.copy 6 2,.read 0 8 0],.go 1⟩
  | 3 => ⟨[.copy 2 0],.go 4⟩
  | _ => ⟨[],.stop⟩

abbrev At (b : Fin 5) (m : Memory) := state blocks (entry blocks b) m
def program : Routine 10 9 := ⟨_,entry blocks 0,instruction blocks⟩

private theorem scan (xs : List Cell) (base : Storage) (stop : Word) (m : Memory) (acc : List Cell)
    (built : Allocated base m.heap (acc.map Cell.addr)) (out : Chain m.heap 1 acc)
    (payload : ∀ c∈xs,HasPayload base c) (links : Links base 8 (xs.map Cell.addr) stop)
    (outside : ∀ c∈xs,Word.ptr c.addr≠stop) (start : m.regs 0=nextAt (xs.map Cell.addr) stop)
    (guard_ : m.regs 1=stop) (stash : m.regs 2=head acc) :
    ∃ n ys, Trace (machine blocks) (At 1 m) (At 3 n) (8*xs.length+1) (m.heap.keys.card+xs.length) ∧
      Allocated base n.heap (ys.map Cell.addr) ∧ Chain n.heap 1 ys ∧ n.regs 2=head ys ∧
      ys.map Cell.point=xs.reverse.map Cell.point++acc.map Cell.point ∧
      ys.map Cell.base=xs.reverse.map Cell.base++acc.map Cell.base := by
  induction xs generalizing m acc with
  | nil =>
    have run := block blocks (b:=1) (dst:=3) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,start,guard_,nextAt])
    exact ⟨m,acc,by simpa [blocks] using run,built,out,stash,by simp,by simp⟩
  | cons c xs ih =>
    obtain ⟨ptr,⟨br,bl,bx,by'⟩⟩ := payload c List.mem_cons_self
    obtain ⟨row,lk,data⟩ := fetch ptr
    have next : row 8=nextAt (xs.map Cell.addr) stop := by simpa [FingerTree.Code.read,lk] using links.1
    have cur : m.regs 0=.ptr c.addr := start
    have clk := built.lookup lk
    have fr := m.fresh_absent
    have ne : c.addr≠m.fresh := fun eq => fr (eq ▸ Finmap.mem_of_lookup_eq_some clk)
    change c.addr≠m.heap.keys.sup Nat.succ at ne
    let r : Fin 9→Word := Function.update (Function.update (fun _ => .nil) 0 (.ptr c.base)) 1 (head acc)
    let heap := m.heap.insert m.fresh r
    let z : Memory := ⟨Function.update (Function.update (Function.update (Function.update m.regs 4 (.ptr c.base))
      6 (.ptr m.fresh)) 2 (.ptr m.fresh)) 0 (nextAt (xs.map Cell.addr) stop),heap⟩
    let fresh : Cell := ⟨m.fresh,c.base,c.point⟩
    have go := block blocks (b:=1) (dst:=2) (m:=m) (n:=m) rfl
      (by simp [blocks,Jump.target,cur,guard_,outside c List.mem_cons_self])
    have body := block blocks (b:=2) (dst:=1) (m:=m) (n:=z)
      (by simp [blocks,runOps,Op.apply,change,cur,clk,data,ne,Finmap.lookup_insert_of_ne,Finmap.insert_insert,
        r,heap,z,Function.update,next,stash,Memory.fresh]) rfl
    have tick : Trace (machine blocks) (At 1 m) (At 1 z) 8 (m.heap.keys.card+1) := by
      simpa [blocks,Op.allocations] using go.then_ body
    have new_ : Allocated base z.heap ((fresh::acc).map Cell.addr) := built.push _ _ fr
    have ext : Extends m.heap z.heap := Extends.insert _ _ _ fr
    have prepared : Chain z.heap 1 (fresh::acc) := ⟨r,Finmap.lookup_insert _,by simp [r,fresh,Function.update],
      by simp [r],⟨br,new_.lookup bl,bx,by'⟩,ext.chain out⟩
    obtain ⟨n,ys,run,all_,chain,last,ps,bs⟩ := ih z (fresh::acc) new_ prepared (fun q h => payload q (.tail _ h))
      links.2 (fun q h => outside q (.tail _ h)) (by simp [z]) (by simp [z,Function.update,guard_])
      (by simp [z,Function.update,fresh,head])
    have size : z.heap.keys.card=m.heap.keys.card+1 := by simp [z,heap,insertKeys,Finset.card_insert_of_notMem fr]
    refine ⟨n,ys,(tick.then_ run).weaken (by simp;omega) (by simp [size];omega),all_,chain,last,?_,?_⟩
    · simpa [fresh] using ps
    · simpa [fresh] using bs

/-- Identity of the separately allocated caller packet in the returned heap. -/
def FreshPacket (d : Directory) (h k : Storage) (ps : List Point) (w : Word) :=
  ∃ xs : List Cell,Allocated h k (xs.map Cell.addr) ∧ w=head xs ∧ Chain k 1 xs ∧
    xs.map Cell.point=ps ∧ ∀ c∈xs,c.base=d.base c.point

/-- A half-open interval in an existing doubly linked hull list. The right
guard's predecessor starts the reverse traversal, which stops at the left
guard. Copying neither scans nor allocates for either untouched side. -/
theorem program_runs (m : Local) (xs : List Cell) (right : ℕ) (left : Word)
    (atRight : m.reg 9=.ptr right) (atLeft : m.reg 1=left)
    (reverse : Links m.heap 8 (right::(xs.map Cell.addr).reverse) left)
    (outside : ∀ c∈xs,Word.ptr c.addr≠left) (payload : ∀ c∈xs,HasPayload m.heap c) :
    ∃ n ys, program.Runs m n (8*xs.length+6) (m.size+xs.length) ∧
      Allocated m.heap n.heap (ys.map Cell.addr) ∧ n.reg 0=head ys ∧ Chain n.heap 1 ys ∧
      ys.map Cell.point=xs.map Cell.point ∧ ys.map Cell.base=xs.map Cell.base := by
  let raw : Memory := ⟨m.reg,m.heap⟩
  let first := nextAt (xs.map Cell.addr).reverse left
  let z : Memory := ⟨Function.update (Function.update m.reg 2 .nil) 0 first,m.heap⟩
  obtain ⟨row,lk,prev⟩ := fetch reverse.1
  have init := block blocks (b:=0) (dst:=1) (m:=raw) (n:=z)
    (by simp [blocks,runOps,Op.apply,raw,z,first,atRight,lk,prev,Function.update]) rfl
  obtain ⟨n,ys,run,built,chain,hd,ps,bs⟩ := scan xs.reverse m.heap left z [] .nil trivial
    (fun c hc => payload c (List.mem_reverse.mp hc)) (by simpa using reverse.2)
    (fun c hc => outside c (List.mem_reverse.mp hc)) (by simp [z,first])
    (by simp [z,Function.update,atLeft]) (by simp [z,Function.update,head])
  let last : Memory := ⟨Function.update n.regs 0 (head ys),n.heap⟩
  have fin := block blocks (b:=3) (dst:=4) (m:=n) (n:=last)
    (by simp [blocks,runOps,Op.apply,last,hd]) rfl
  have len : ys.length=xs.length := by simpa using congrArg List.length ps
  have size := built.size
  simp only [List.length_map,len] at size
  refine ⟨⟨last.regs,last.heap⟩,ys,⟨entry blocks 4,halt blocks (b:=4) rfl rfl last,
    ((init.then_ run).then_ fin).weaken ?_ ?_⟩,built,by simp [last],chain,by simpa using ps,by simpa using bs⟩
  · simp [blocks];omega
  · simp [blocks,raw,z,Op.allocations,Store.size,size]

/-- The guard fields come from the full resident hull representation. For
an empty prefix/suffix its guard is the null word/header respectively. -/
theorem from_thread_owned (m : Local) (d : Directory) (node : ℕ) (pre segment post : List Cell)
    (thread : Thread m.heap node (pre++segment++post))
    (bases : ∀ c∈segment,c.base=d.base c.point)
    (atRight : m.reg 9=.ptr ((headAddr post).getD node)) (atLeft : m.reg 1=ptr (lastAddr pre)) :
    ∃ n ys, program.Runs m n (8*segment.length+6) (m.size+segment.length) ∧
      Allocated m.heap n.heap (ys.map Cell.addr) ∧ n.reg 0=head ys ∧
      ForkPath.Packet d n.heap (segment.map Cell.point) (n.reg 0) ∧ ys.map Cell.point=segment.map Cell.point ∧ FreshPacket d m.heap n.heap (segment.map Cell.point) (n.reg 0) := by
  let A := (pre.map Cell.addr).reverse
  let B := (segment.map Cell.addr).reverse
  have left : nextAt A .nil=ptr (lastAddr pre) := reverseLast pre
  have get (x : ℕ) (front : List ℕ) (all_ : Links m.heap 8 (front++((x::B)++A)) .nil) :
      Links m.heap 8 (x::B) (ptr (lastAddr pre)) := by
    have rest := ((links_append front ((x::B)++A) .nil).mp all_).2
    rw [←left];exact ((links_append (x::B) A .nil).mp rest).1
  have reverse : Links m.heap 8 ((headAddr post).getD node::B) (ptr (lastAddr pre)) := by
    cases post with
    | nil => exact get node [] (by simpa [A,B] using thread.backward)
    | cons c cs => exact get c.addr (node::(cs.map Cell.addr).reverse) (by simpa [A,B] using thread.backward)
  have outside (c : Cell) (hc : c∈segment) : Word.ptr c.addr≠ptr (lastAddr pre) := by
    cases last : lastAddr pre with
    | none => simp [ptr]
    | some x =>
      intro eq
      have hit : c.addr∈pre.map Cell.addr := Word.ptr.inj eq ▸ lastAddr_mem last
      have unique := (List.nodup_cons.mp thread.unique).2
      rw [List.map_append,List.map_append] at unique
      exact (List.nodup_append.mp (List.nodup_append.mp unique).1).2.2 c.addr hit c.addr (List.mem_map_of_mem hc) rfl
  obtain ⟨n,ys,run,built,hd,chain,ps,bs⟩ := program_runs m segment _ _ atRight atLeft reverse outside
    (fun c hc => SourceSplice.Chain.hasPayload thread.cells (by simp [hc]))
  have same : ys.map Cell.base=ys.map (d.base ∘ Cell.point) := by
    rw [bs,←List.map_map,ps,List.map_map]
    exact List.map_eq_map_iff.mpr bases
  exact ⟨n,ys,run,built,hd,⟨ys,hd,chain,ps,List.map_eq_map_iff.mp same⟩,ps,ys,built,hd,chain,ps,List.map_eq_map_iff.mp same⟩

theorem from_thread (m : Local) (d : Directory) (node : ℕ) (pre segment post : List Cell)
    (thread : Thread m.heap node (pre++segment++post))
    (bases : ∀ c∈segment,c.base=d.base c.point)
    (atRight : m.reg 9=.ptr ((headAddr post).getD node)) (atLeft : m.reg 1=ptr (lastAddr pre)) :
    ∃ n ys, program.Runs m n (8*segment.length+6) (m.size+segment.length) ∧
      Allocated m.heap n.heap (ys.map Cell.addr) ∧ n.reg 0=head ys ∧
      ForkPath.Packet d n.heap (segment.map Cell.point) (n.reg 0) ∧ ys.map Cell.point=segment.map Cell.point := by
  obtain ⟨n,ys,run,built,hd,packet,ps,_⟩ := from_thread_owned m d node pre segment post thread bases atRight atLeft
  exact ⟨n,ys,run,built,hd,packet,ps⟩

end DCH.JoinDelete.Physical.PacketCopy

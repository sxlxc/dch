module

public import DCH.Merger.Machine.ReplacePublished
public import DCH.Machine.RegisterBank

/-! Run the ordinary two-source creation and initialize the public neighbor
and incoming-bridge links before transferring its output packet. The
initialization reuses the very packet already constructed by creation. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice SharedHandle
open SharedHandle.Creation SharedHandle.Alignment BridgeCode
open Publish (Allocated)
open scoped Classical

def buildSources : Routine 10 9 := ⟨_,createStart,createCode⟩
def create : Routine R F := .seq 5 (buildSources.bank 182) initPublic

private theorem packet_allocated (h : Storage) (ids : List ℕ) (nd : ids.Nodup)
    (live : ∀ a ∈ ids, a ∈ h.keys) :
    Allocated (ids.foldl (fun k i => k.erase i) h) h ids := by
  induction ids generalizing h with
  | nil => exact .nil
  | cons a ids ih =>
    have tail := ih (h.erase a) (List.nodup_cons.mp nd).2 (fun i hi => by
      have ne : i ≠ a := fun e => (List.nodup_cons.mp nd).1 (e ▸ hi)
      simpa [Finmap.mem_keys,Finmap.mem_erase,ne] using live i (.tail _ hi))
    obtain ⟨row, lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp (live a List.mem_cons_self)))
    have fresh : a ∉ (h.erase a).keys := by simp [Finmap.mem_keys]
    have same : (h.erase a).insert a row = h := by
      apply Finmap.ext_lookup
      intro i
      by_cases eq : i=a
      · subst i; simpa using lk.symm
      · rw [Finmap.lookup_insert_of_ne _ eq,Finmap.lookup_erase_ne eq]
    have pushed := tail.push a row fresh
    rw [same] at pushed
    exact pushed

private theorem packet_on_large {h : Storage} {w ids vals}
    (packet : Nodes Creation.program h w ids vals) : Nodes (interface create) h w ids vals := by
  induction packet with
  | nil => exact .nil
  | cons lk v _ ih => exact .cons lk v ih

private theorem packet_live {h : Storage} {w ids vals} (packet : Nodes Creation.program h w ids vals) :
    ∀ i ∈ ids, i ∈ h.keys := by
  induction packet with
  | nil => simp
  | cons lk _ _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | mem
    · exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
    · exact ih i mem

/-- Creation before the caller consumes its output. A following initialization
pass can use register 9 and the real output packet, including on empty inputs. -/
theorem source_packet_clean (m : Memory) (extra : Fin 182 → Word) (I : Inputs) (legal : I.Legal) (A B : List Cell)
    (lhs : m.regs 0=head A) (rhs : m.regs 1=head B) (a : Chain m.heap 1 A) (b : Chain m.heap 1 B)
    (nd : (addresses A B).Nodup) (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right) :
    let s := (⟨m.regs,m.heap⟩ : Store 10 9).extend extra
    ∃ (mid : Mem) (base : Memory) (dir l r : ℕ) (es : List Item) (ids : List ℕ),
      (buildSources.bank 182).Runs s mid (112*(A.length+B.length)+94) (m.heap.keys.card+2*(A.length+B.length)+3) ∧
      Ready base I dir l r A B es ∧ mid.reg 9=.ptr dir ∧ Allocated base.heap mid.heap ids ∧
      Nodes (interface create) mid.heap (mid.reg 2) ids (I.visible.map (locate es)) ∧
      base.heap.keys.card≤m.heap.keys.card+A.length+B.length+3 ∧
      ∀q∈I.points,q∉I.visible → read base.heap (locate es q) 5=some .nil := by
  obtain ⟨r,ev,dir,l,k,es,state,vals,work,peak,space,_,_,_,hidden⟩ := Creation.run_framed_clean m I legal A B lhs rhs a b nd pa pb
  obtain ⟨last,call,⟨ids,nodes,unique,heap⟩,time,size⟩ := ev
  let mid : Store 10 9 := ⟨last.reg,last.heap⟩
  have al : Allocated r.state.heap last.heap ids := by
    rw [heap]; exact packet_allocated _ _ unique (packet_live nodes)
  have short : buildSources.Runs ⟨m.regs,m.heap⟩ mid call.time call.space :=
    ⟨last.pc,call.halted,Branch.trace_call call⟩
  have run := buildSources.bank_runs extra short
  have packet : Nodes (interface create) (mid.extend extra).heap ((mid.extend extra).reg 2) ids (I.visible.map (locate es)) := by
    rw [←vals]; exact packet_on_large nodes
  refine ⟨_,_,_,_,_,_,_,run.mono (time ▸ work) (size ▸ peak),state,?_,al,packet,space,hidden⟩
  have root := state.roots.current
  rw [heap] at root
  exact root

theorem source_packet (m : Memory) (extra : Fin 182 → Word) (I : Inputs) (legal : I.Legal) (A B : List Cell)
    (lhs : m.regs 0=head A) (rhs : m.regs 1=head B) (a : Chain m.heap 1 A) (b : Chain m.heap 1 B)
    (nd : (addresses A B).Nodup) (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right) :
    let s := (⟨m.regs,m.heap⟩ : Store 10 9).extend extra
    ∃ (mid : Mem) (base : Memory) (dir l r : ℕ) (es : List Item) (ids : List ℕ),
      (buildSources.bank 182).Runs s mid (112*(A.length+B.length)+94) (m.heap.keys.card+2*(A.length+B.length)+3) ∧
      Ready base I dir l r A B es ∧ mid.reg 9=.ptr dir ∧ Allocated base.heap mid.heap ids ∧
      Nodes (interface create) mid.heap (mid.reg 2) ids (I.visible.map (locate es)) ∧
      base.heap.keys.card≤m.heap.keys.card+A.length+B.length+3 := by
  obtain ⟨u,base,dir,l,r,es,ids,run,ready,root,al,packet,space,_⟩ := source_packet_clean m extra I legal A B lhs rhs a b nd pa pb
  exact ⟨u,base,dir,l,r,es,ids,run,ready,root,al,packet,space⟩

/-- The returned source and public fields suffice for a caller-selected legal
lookup on either side, after the caller has consumed the creation output. -/
structure EntryImage (h : Storage) (I : Inputs) (loc : Point → ℕ) (src : Bool → List Cell) : Prop where
  sources : SourceLinks h I loc src
  neighbors : Doubly h (I.visible.map loc)
  bridges : Incoming h I loc
  table : ∃ dir l r es, ∃ regs : Fin 10 → Word,
    Ready ⟨regs,h⟩ I dir l r (src false) (src true) es ∧ ∀ p∈(src false++src true).map Cell.point,locate es p=loc p

set_option maxRecDepth 8000 in
theorem create_runs (m : Memory) (extra : Fin 182 → Word) (I : Inputs) (legal : I.Legal)
    (A B : List Cell) (lhs : m.regs 0=head A) (rhs : m.regs 1=head B)
    (a : Chain m.heap 1 A) (b : Chain m.heap 1 B) (nd : (addresses A B).Nodup)
    (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right) :
    let s := (⟨m.regs,m.heap⟩ : Store 10 9).extend extra
    ∃ (res : CallResult (interface create).machine.State) (loc : Point → ℕ),
      (interface create).evaluates (create.state create.first s) res ∧
      EntryImage res.state.heap I loc (fun d => if d then B else A) ∧
      res.output=I.visible.map loc ∧
      res.time≤112*(A.length+B.length)+95+initCost I.visible.length ∧
      res.peak≤m.heap.keys.card+2*(A.length+B.length)+3 ∧
      res.state.heap.keys.card≤m.heap.keys.card+A.length+B.length+3 := by
  let s := (⟨m.regs,m.heap⟩ : Store 10 9).extend extra
  obtain ⟨mid,base,dir,l,k,es,ids,first,state,_,al,packet,space⟩ :=
    source_packet m extra I legal A B lhs rhs a b nd pa pb
  let loc := locate es
  have sourceMem (q : Point) (hq : q∈I.visible) : q∈(A++B).map Cell.point := by
    have un := upperVertices_subset _ (mem_upperChain.mp hq)
    simpa [Inputs.points, ←pa, ←pb] using un
  have injective := state.indexed.uniqueHandle
  have visibleND : I.visible.Nodup := (upperChain_increasing I.points).imp (fun h e => h.ne (congrArg Prod.fst e))
  have distinct := visibleND.map_on (f:=loc)
    (fun x hx y hy eq => injective x (sourceMem x hx) y (sourceMem y hy) eq)
  have existsRow (q : Point) (hq : q∈I.visible) : loc q∈base.heap.keys := by
    obtain ⟨base,row⟩ := (state.indexed.refs q (sourceMem q hq)).1
    exact Retained.read_live row.primary
  obtain ⟨u,init,alloc,packet',dbl,inc,marks⟩ := initialize_packet I loc mid base.heap
    al packet (ready_members state) distinct existsRow
  have all := Routine.seq_runs 5 first init
  obtain ⟨pc, halt, walk⟩ := all
  obtain ⟨full, steps, high⟩ := walk.call halt
  let res : CallResult (interface create).machine.State :=
    ⟨{create.state pc u with heap := publicFields base.heap I loc},I.visible.map loc,full.time,full.space⟩
  have eval : (interface create).evaluates (create.state create.first s) res :=
    ⟨_,full,⟨ids,packet',alloc.nodup,by
      change ({create.state pc u with heap := publicFields base.heap I loc} : (interface create).machine.State) = _
      exact congrArg (fun (k : Storage) => ({create.state pc u with heap:=k} : (interface create).machine.State)) alloc.erase.symm⟩,rfl,rfl⟩
  have endSize := first.output_size
  refine ⟨res,loc,eval,⟨sources_initialized state,dbl,inc,dir,l,k,es,_,ready_initialized state marks,fun _ _ => rfl⟩,rfl,?_,?_,?_⟩
  · change full.time ≤ _
    omega
  · change full.space ≤ _
    change full.space ≤ max (m.heap.keys.card+2*(A.length+B.length)+3) mid.size at high
    omega
  · change (publicFields base.heap I loc).keys.card ≤ _
    simpa [publicFields] using space

end DCH.Merger.Physical.PaperReplace

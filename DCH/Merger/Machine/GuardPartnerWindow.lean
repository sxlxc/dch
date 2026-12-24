module

public import DCH.Merger.Machine.PaperSharedSource
public import DCH.Machine.RegisterMap
import Mathlib.Tactic

/-! A shared edited predecessor gives a constant-time finger into the
opposite source. Starting at its successor, the native stream merge reads
only through the last fresh column and returns the exact partner marks. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.GuardPartners
open PointerMachine FingerTree.Code SourceSplice BridgeCode SharedHandle Alignment Creation Register Overlay TwoSource ContactPartners
open scoped Classical

def layout : Fin 10 ↪ Reg :=
  ⟨fun i => ⟨120+i.val,by change 120+i.val<192;omega⟩,fun i j eq => Fin.ext (by have := congrArg Fin.val eq;dsimp at this;omega)⟩

def scanner : Routine 10 9 := ⟨_,Discovery.scanner.first,Discovery.scanner.code⟩

def openWindow (d : Bool) : Code :=
  .seq (load 7 2 121) <| .seq (load 121 (side (!d)) 121) <| .seq (load 121 1 121)
    (assignments [.copy 29 120,.clear 122])

def window (d : Bool) : Routine R F := .seq 5 ((openWindow d).code 5) (RegisterMap.program scanner layout)

theorem chain_suffix {h : Storage} {f : Fin 9} (ys xs : List Cell) (old : Chain h f (ys++xs)) :
    Chain h f xs := by
  induction ys with
  | nil => exact old
  | cons z zs ih => exact ih old.tail

private theorem open_exec (s : Mem) (d : Bool) (a b : Cell) (k : ℕ) (next : Word)
    (guard_ : s.reg 7=.ptr a.addr) (back : read s.heap a.addr 2=some (.ptr k))
    (owner_ : read s.heap k (side (!d))=some (.ptr b.addr)) (after_ : read s.heap b.addr 1=some next) :
    (openWindow d).exec s=some ((((s.put 121 (.ptr k)).put 121 (.ptr b.addr)).put 121 next).put 120 (s.reg 29) |>.put 122 .nil) := by
  have a₁ := read_exec (s:=s) (d:=121) guard_ back
  have a₂ := read_exec (s:=s.put 121 (.ptr k)) (b:=121) (d:=121) (by simp [Store.put]) owner_
  have a₃ := read_exec (s:=(s.put 121 (.ptr k)).put 121 (.ptr b.addr)) (b:=121) (d:=121) (by simp [Store.put]) after_
  simp only [openWindow,Script.exec,a₁,a₂,a₃,Option.bind_some]
  rfl

/-- Run the native register-relocated scanner from any locally justified
opposite finger. Only the consumed suffix prefix contributes visits. -/
theorem scan_from (s : Mem) (xs pre ys : List Cell)
    (packet : s.reg 120=head xs) (other : s.reg 121=head ys) (zero : s.reg 122=.nil)
    (cx : Chain s.heap 1 xs) (cy : Chain s.heap 1 ys)
    (ox : Increasing xs) (oy : Increasing ys) (miss : ∀q∈xs,∀b∈pre,b.point≠q.point) :
    ∃ t visited rest,(RegisterMap.program scanner layout).Runs s t (16*xs.length+6*visited.length+1) s.size ∧
      ys=visited++rest ∧ (∀c∈visited,∃q∈xs,c.point.1<q.point.1) ∧ Patch s.heap t.heap (xs.map Cell.addr) ∧
      t.heap.keys=s.heap.keys ∧ (∀q∈xs,read t.heap q.addr 5=some (ptr ((Partners.partner q.point (pre++ys)).map Cell.addr))) ∧
      ∀i : Reg,i.val<120 → t.reg i=s.reg i := by
  let small := RegisterMap.gather layout s
  let m : Memory := ⟨small.reg,small.heap⟩
  have init : Partners.Finger m xs ys := ⟨packet,other,zero⟩
  obtain ⟨n,tail,run,found,exact_⟩ := Partners.window_excluding m init cx cy ox oy miss
  obtain ⟨visited,cut,upper⟩ := found.consumed
  let t := RegisterMap.store layout s.reg (⟨n.regs,n.heap⟩ : Store 10 9)
  have scanned : scanner.Runs small ⟨n.regs,n.heap⟩ (16*xs.length+6*(ys.length-tail.length)+1) s.size :=
    ⟨Discovery.scanner.last,Discovery.scanner.halt,run⟩
  have large : (RegisterMap.program scanner layout).Runs s t (16*xs.length+6*(ys.length-tail.length)+1) s.size := by
    simpa only [small,RegisterMap.store_gather] using RegisterMap.runs scanner layout s.reg scanned
  have cost : ys.length-tail.length=visited.length := by rw [cut,List.length_append];omega
  refine ⟨t,visited,tail,cost ▸ large,cut,upper,Discovery.discover_patch found,found.keys,exact_,?_⟩
  intro i little
  apply RegisterMap.outside
  intro j eq;have bad := congrArg Fin.val eq;change 120+j.val=i.val at bad;omega

theorem mark_window {base : Memory} (s : Mem) {I dir l r A B es d p L xs pkt}
    (data : Native.OpenInput base (Narrow (beforeCall s (locate es p) dir)) xs pkt I dir l r A B es d p L)
    (legal : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point)
    (g : Guards (cells d A B) I.visible p) {a : Cell} (near : g.before.getLast?=some a)
    (shared : a.point∈I.side (!d)) (cursor : s.reg 7=.ptr a.addr) :
    ∃ t lo b visited rest,(window d).Runs s t ((openWindow d).cost+1+(16*xs.length+6*visited.length+1)) s.size ∧
      cells (!d) A B=lo++b::(visited++rest) ∧ b.point=a.point ∧
      (∀ c∈visited,a.point.1<c.point.1 ∧ ∃q∈xs,c.point.1<q.point.1) ∧
      Patch s.heap t.heap (xs.map Cell.addr) ∧ t.heap.keys=s.heap.keys ∧
      (∀q∈xs,read t.heap q.addr 5=some (ptr ((Partners.partner q.point (cells (!d) A B)).map Cell.addr))) ∧
      ∀i : Reg,i.val<120 → t.reg i=s.reg i := by
  have old := data.ready
  obtain ⟨b,bm,eq⟩ := old.find shared
  obtain ⟨lo,hi,split⟩ := List.append_of_mem bm
  change cells (!d) A B=lo++b::hi at split
  obtain ⟨v,valid,_,_,id,fresh⟩ := legal.splice_view old.legal gone
  have sources := sources_of_ready old
  have prev : a∈cells d A B := g.source ▸ List.mem_append_left _ (List.mem_of_mem_getLast? near)
  have guardGeom := Capture.near_geometry valid (g.source ▸ (old.side_points d).trans (old.legal.side_canonical d)) (g.point.trans id.symm) false
  have left : v.leftEnd=some a.point := by simpa [Capture.nearAt,Capture.chosen,near] using guardGeom.symm
  have low (q : Cell) (m : q∈xs) : a.point.1<q.point.1 := (valid.fresh_column q.point (fresh.symm ▸ List.mem_map_of_mem m)).1 _ left
  have order := old.order (!d)
  rw [split] at order
  obtain ⟨_,bhi,lohi⟩ := List.pairwise_append.mp order
  have before (q : Cell) (m : q∈xs) (z : Cell) (hz : z∈lo++[b]) : z.point.1<q.point.1 := by
    rcases List.mem_append.mp hz with inLo|atB
    · exact (lohi z inLo b List.mem_cons_self).trans (eq ▸ low q m)
    · obtain rfl := List.mem_singleton.mp atB;exact eq ▸ low q m
  obtain ⟨e,em,own,_,loc⟩ := old.members prev
  have back : read s.heap a.addr 2=some (.ptr (locate es a.point)) := Extends.read data.ext (loc.symm ▸ (old.refs e em).2.1 d _ own)
  have next : read s.heap b.addr 1=some (head hi) := by
    have h := Extends.read data.ext (sources.adjacent (!d) lo b hi split).2
    cases hi <;> exact h
  have other : read s.heap (locate es a.point) (side (!d))=some (.ptr b.addr) :=
    Extends.read data.ext (eq ▸ sources.owner (!d) b bm)
  let u := ((((s.put 121 (.ptr (locate es a.point))).put 121 (.ptr b.addr)).put 121 (head hi)).put 120 (s.reg 29)).put 122 .nil
  have entered := ((openWindow d).sound 5 (open_exec s d a b _ _ cursor back other next)).1
  have packet : s.reg 29=head xs := data.head
  obtain ⟨_,_,opposite,_⟩ := Discovery.inputs (m:=Narrow (beforeCall s (locate es p) dir)) old d data.ext
  have suffix : Chain u.heap 1 hi := chain_suffix lo (b::hi) (split ▸ opposite) |>.tail
  obtain ⟨t,visited,rest,run,cut,upper,patch,keys,marks,frame⟩ := scan_from u xs (lo++[b]) hi
    (by simpa [u,Store.put,Function.update] using packet) (by simp [u,Store.put,Function.update]) rfl data.chain suffix
    (Discovery.increasing old.legal legal gone) (List.pairwise_cons.mp bhi).2 (fun q qm z zm eq => (before q qm z zm).ne (congrArg Prod.fst eq))
  refine ⟨t,lo,b,visited,rest,(Routine.seq_runs 5 entered run).mono le_rfl (by change max s.size s.size≤s.size;simp),cut ▸ split,eq,?_,patch,keys,?_,?_⟩
  · intro c mem
    exact ⟨eq ▸ (List.pairwise_cons.mp bhi).1 c (cut ▸ List.mem_append_left _ mem),upper c mem⟩
  · intro q qm;simpa only [split,List.append_assoc,List.singleton_append] using marks q qm
  · intro i little
    have off (r : Reg) (big : 120≤r.val) : i≠r := fun eq => (lt_of_lt_of_le little big).ne (congrArg Fin.val eq)
    rw [frame i little];simp [u,Store.put,off 120 (by decide),off 121 (by decide),off 122 (by decide)]

def windowSource (d : Bool) : Routine R F := .seq 5 (window d) (callSource d)

theorem window_source_runs {base : Memory} (s : Mem) {I dir l r A B es d p L xs pkt}
    (data : Native.OpenInput base (Narrow (beforeCall s (locate es p) dir)) xs pkt I dir l r A B es d p L)
    (legal : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point) (away : p∉I.side (!d))
    (g : Guards (cells d A B) I.visible p) {a : Cell} (near : g.before.getLast?=some a)
    (shared : a.point∈I.side (!d)) (cursor : s.reg 7=.ptr a.addr)
    (privacy : ∀q∈xs,q.base∉[dir,l,r]) (pivot : s.reg 0=.ptr g.old.addr) :
    let other := oldAt I es (cells (!d) A B)
    ∃ t lo b visited rest marked registered joined retired pre old post ids, (windowSource d).Runs s t
        ((openWindow d).cost+1+(16*xs.length+6*visited.length+1)+1+sourceTime xs.length)
        (s.size+newCount other xs) ∧ cells (!d) A B=lo++b::(visited++rest) ∧ b.point=a.point ∧
      (∀ c∈visited,a.point.1<c.point.1 ∧ ∃q∈xs,c.point.1<q.point.1) ∧
      t.heap=joined.heap ∧ Extends retired.heap t.heap ∧ t.reg 0=.ptr (locate es p) ∧ Ports s t l r ∧ old.point=p ∧ Patch s.heap marked.heap (xs.map Cell.addr) ∧
      ∃ st : Transition d base marked registered joined retired I dir l r A B es pre old post xs ids pkt,
        Staged ⟨retired.regs,t.heap⟩ st.model.next dir l r st.model.A' st.model.B' st.model.loc I.visible := by
  obtain ⟨u,lo,b,visited,rest,run,layout_,eq,bounds,patch,keys,marks,frame⟩ := mark_window s data legal gone g near shared cursor
  have orig : g.old∈cells d A B := (congrArg (fun ys => g.old∈ys) g.source).mpr (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨e,mem,atSide,_,loc⟩ := data.ready.members orig
  have stored := (data.ready.refs e mem).2
  have back : read base.heap g.old.addr 2=some (.ptr (locate es p)) := by
    have h := stored.1 d _ atSide
    rw [←loc,g.point] at h;exact h
  have parent : read base.heap (locate es p) 8=some (.ptr dir) := by rw [←g.point,loc];exact stored.2.1
  have preserve (i : Reg) (member : i∈callerPorts) : u.reg i=s.reg i := by
    apply frame
    simp only [callerPorts,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨t,m,reg,j,n,pre,o,post,ids,run',out,extends_,arg,ports,pt,footprint_,st,stage⟩ :=
    shared_from s data legal gone away privacy pivot back parent run patch keys marks preserve
  exact ⟨t,lo,b,visited,rest,m,reg,j,n,pre,o,post,ids,run',layout_,eq,bounds,out,extends_,arg,ports,pt,footprint_,st,stage⟩

end DCH.Merger.Physical.PaperReplace.GuardPartners

module

public import DCH.Merger.Machine.ReverseVisible
public import DCH.Merger.Machine.OutputChain
public import DCH.Merger.Machine.Packets
import Mathlib.Tactic

/-! A complete pointer-machine call for the static visible part of merger
creation. It starts with both actual caller lists, permits common points
and shared base addresses, and publishes stable input-cell locators. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.StaticCreate
open PointerMachine FingerTree.Code FingerTree.Code.Flow

abbrev revCode := instruction ReverseMachine.blocks
abbrev revEntry := entry ReverseMachine.blocks 0
abbrev phase := Link.thenCode UnionScan.text_ revCode revEntry
abbrev outCode := instruction OutputMachine.blocks
abbrev outEntry := entry OutputMachine.blocks 0
abbrev text_ := Link.thenCode phase outCode outEntry
abbrev start := Link.left (Fintype.card (Pos OutputMachine.blocks)) (Link.left (Fintype.card (Pos ReverseMachine.blocks))
  (Link.left (Fintype.card (Pos ScanMachine.blocks)) (entry MergeMachine.blocks 0)))
abbrev program := standard text_ start

private theorem export_nodes {h : Storage} {w ns xs} (s : Nodes Publish.program h w ns xs) : Nodes program h w ns xs := by
  induction s with
  | nil => exact .nil
  | cons lk data _ next => exact .cons lk data next

private theorem stopped (n : Memory) : UnionScan.text_ (UnionScan.final_ n).pc=.halt := by
  rw [show (UnionScan.final_ n).pc=Link.right _ (entry ScanMachine.blocks 9) from rfl,UnionScan.text_,Link.right_code]
  have h := halt ScanMachine.blocks (b:=9) rfl rfl n
  change UnionScan.scanCode (entry ScanMachine.blocks 9)=.halt at h
  rw [h]; rfl

def startAt (m : Memory) : program.machine.State := ⟨start,m.regs,m.heap⟩

theorem from_lists (A B : List Cell) (m : Memory) (a : Chain m.heap 1 A) (b : Chain m.heap 1 B)
    (left : m.regs 0=head A) (right : m.regs 1=head B) (acc : m.regs 2=.nil) (null : m.regs 3=.nil)
    (distinct : MergeMachine.Unique (A++B))
    (ordA : (A.map Cell.point).Pairwise (fun p q => p.1 ≤ q.1))
    (ordB : (B.map Cell.point).Pairwise (fun p q => p.1 ≤ q.1)) :
    ∃ res : CallResult program.machine.State, ∃ out : List Cell,
      program.evaluates (startAt m) res ∧ res.output=out.map Cell.addr ∧ out ⊆ A++B ∧
      out.map Cell.point=UpperChain ((A.map Cell.point).toFinset ∪ (B.map Cell.point).toFinset) ∧
      Chain res.state.heap 1 A ∧ Chain res.state.heap 1 B ∧ Chain res.state.heap 5 out ∧ Chain res.state.heap 7 out.reverse ∧
      res.state.heap.keys=m.heap.keys ∧
      res.time ≤ 60*(A.length+B.length)+12*out.length+24 ∧ res.peak ≤ m.heap.keys.card+out.length := by
  obtain ⟨n,out,scan,keys,ca,cb,chain,top,from_input,meaning⟩ := UnionScan.run A B m a b left right acc null distinct ordA ordB
  obtain ⟨r,rev,frame,cur,_,empty,zero,rewound⟩ := ReverseMachine.run out n chain top
  obtain ⟨z,ids,publish,allocated,nodes⟩ := OutputMachine.loop out.reverse r.heap rewound r [] [] .nil (empty ▸ Nodes.nil) cur zero
  have mid := Link.sequence_runs revEntry scan rev (stopped n) rfl rfl rfl
  have hrev := halt ReverseMachine.blocks (b:=4) rfl rfl r
  change revCode (entry ReverseMachine.blocks 4)=.halt at hrev
  have stop : phase (Link.right _ (entry ReverseMachine.blocks 4))=.halt := by rw [phase,Link.right_code,hrev]; rfl
  have path := Link.sequence_runs outEntry mid publish stop rfl rfl rfl
  let last := Link.liftState text_ (Link.right _) (OutputMachine.At 2 z)
  have hout := halt OutputMachine.blocks (b:=2) rfl rfl z
  change outCode (entry OutputMachine.blocks 2)=.halt at hout
  have halts : program.machine.code last.pc=.halt := by change text_ (Link.right _ (entry OutputMachine.blocks 2))=.halt; rw [text_,Link.right_code,hout]; rfl
  have bound : Trace program.machine (startAt m) last (60*(A.length+B.length)+12*out.length+24) (m.heap.keys.card+out.length) := by
    apply path.weaken
    · rw [List.length_reverse]; omega
    · change max (max (max (max m.heap.keys.card n.heap.keys.card) n.heap.keys.card) r.heap.keys.card)
        (r.heap.keys.card+out.reverse.length) ≤ _
      rw [←frame.1,keys,List.length_reverse]; omega
  obtain ⟨c,time,space⟩ := bound.call halts
  let res : CallResult program.machine.State := ⟨{last with heap:=r.heap},out.map Cell.addr,c.time,c.space⟩
  have outNodes : Nodes program z.heap (z.regs 2) ids (out.map Cell.addr) :=
    export_nodes (by simpa [List.map_reverse] using nodes)
  refine ⟨res,out,⟨last,c,⟨ids,outNodes,allocated.nodup,?_⟩,rfl,rfl⟩,rfl,from_input,meaning,
    frame.chain (by decide) (by decide) (by decide) ca,frame.chain (by decide) (by decide) (by decide) cb,
    frame.chain (by decide) (by decide) (by decide) chain,rewound,frame.1.symm.trans keys,time,space⟩
  change {last with heap:=r.heap} = {last with heap:=ids.foldl _ z.heap}
  rw [allocated.erase]

theorem row_of_mem {h : Storage} {f xs} (chain : Chain h f xs) {q : Cell} (mem : q ∈ xs) :
    (∃ row, h.lookup q.addr=some row ∧ row 0=.ptr q.base) ∧ Base h q := by
  induction xs with
  | nil => simp at mem
  | cons p ps ih =>
    obtain ⟨r,lk,base,_,pt,tail⟩ := chain
    exact (List.mem_cons.mp mem).elim (fun e => e ▸ ⟨⟨r,lk,base⟩,pt⟩) (ih tail)

theorem read_cell {s : program.machine.State} {f xs} (chain : Chain s.heap f xs) {p : Cell} (mem : p ∈ xs) :
    program.baseOf s p.addr=some p.base ∧ program.read s p.addr=some p.point := by
  obtain ⟨⟨r,lk,base⟩,⟨raw,rd,px,py⟩⟩ := row_of_mem chain mem
  have addr : program.baseOf s p.addr=some p.base := by
    simp [Program.baseOf,lk,show program.field 0=(0 : Fin 9) from rfl,base]
  have point : program.pointAt s p.base=some p.point := by
    simp [Program.pointAt,rd,show program.field 0=(0 : Fin 9) from rfl,show program.field 1=(1 : Fin 9) from rfl,px,py]
  exact ⟨addr,by simp [Program.read,addr,point]⟩

/-- The exact public creation packets, with the permitted reuse on the
second source. After transfer, each returned locator dereferences into
its original caller record and the two initial source threads are intact. -/
theorem create_visible (I : Inputs) (legal : I.Legal) (reuse : Point → Option ℕ) :
    let a := program.marshal program.blank I.left
    let b := program.marshalUsing a.state reuse I.right
    let initial := program.start b.state program.createLabel a.head b.head
    (∀ p ∈ I.right, ∀ i, reuse p=some i → (p,i) ∈ a.bases) →
    ∃ res : CallResult program.machine.State, ∃ A B out : List Cell,
      program.evaluates initial res ∧ res.output=out.map Cell.addr ∧ out.map Cell.point=I.visible ∧
      (∀ q ∈ out, program.baseOf res.state q.addr=some q.base ∧ program.read res.state q.addr=some q.point) ∧
      (∀ q ∈ out, (q.point,q.base) ∈ a.bases ∨ (q.point,q.base) ∈ b.bases) ∧
      A.map (fun q => (q.point,q.base))=a.bases ∧ B.map (fun q => (q.point,q.base))=b.bases ∧
      head A=a.head ∧ head B=b.head ∧ out ⊆ A++B ∧ A.map Cell.point=I.left ∧ B.map Cell.point=I.right ∧ MergeMachine.Unique (A++B) ∧
      Chain res.state.heap 1 A ∧ Chain res.state.heap 1 B ∧ Chain res.state.heap 5 out ∧ Chain res.state.heap 7 out.reverse ∧
      res.time ≤ 72*(I.left.length+I.right.length)+24 ∧ res.peak ≤ 3*(I.left.length+I.right.length) ∧
      res.state.heap.keys.card ≤ 2*(I.left.length+I.right.length) := by
  dsimp only
  intro allowed
  let a := program.marshal program.blank I.left
  let b := program.marshalUsing a.state reuse I.right
  let initial := program.start b.state program.createLabel a.head b.head
  obtain ⟨A,aa⟩ := decode_packet (code:=text_) (entry:=start) program.blank (fun _ => none) I.left (by simp)
  change Decoded program.blank a I.left A at aa
  obtain ⟨B,bb⟩ := decode_packet (code:=text_) (entry:=start) a.state reuse I.right (by
    intro p hp addr eq
    have yes := allowed p hp addr eq
    rw [←aa.bases] at yes
    obtain ⟨q,mem,id⟩ := List.mem_map.mp yes
    obtain ⟨ep,eb⟩ := Prod.mk.inj id
    obtain ⟨r,lk,px,py⟩ := (row_of_mem aa.chain mem).2
    exact ⟨r,eb ▸ lk,ep ▸ px,ep ▸ py⟩)
  change Decoded a.state b I.right B at bb
  let m : Memory := ⟨initial.reg,initial.heap⟩
  have regs (i : Fin 10) (x : i ≠ 0) (y : i ≠ 1) : m.regs i=.nil := by
    simp [m,initial,Program.start,show program.port 0=(0 : Fin 10) from rfl,show program.port 1=(1 : Fin 10) from rfl,
      Function.update,x,y,bb.registers,aa.registers,Program.blank]
  have ca : Chain m.heap 1 A := bb.old.chain aa.chain
  have cb : Chain m.heap 1 B := bb.chain
  have dis : MergeMachine.Unique (A++B) := by
    rw [MergeMachine.Unique,List.map_append,List.nodup_append]
    exact ⟨aa.distinct,bb.distinct,fun _ ha _ hb eq => bb.fresh _ hb (eq ▸ aa.chain.live _ ha)⟩
  have orderL : (A.map Cell.point).Pairwise (fun p q => p.1≤q.1) := aa.values ▸ legal.1 ▸ (upperChain_increasing _).imp (fun h => h.le)
  have orderR : (B.map Cell.point).Pairwise (fun p q => p.1≤q.1) := bb.values ▸ legal.2 ▸ (upperChain_increasing _).imp (fun h => h.le)
  obtain ⟨res,out,run,report,ownership,hull,left,right,chain,rewound,keys,time,space⟩ := from_lists A B m ca cb
    (by simpa [m,initial,Program.start,show program.port 0=(0 : Fin 10) from rfl,show program.port 1=(1 : Fin 10) from rfl,Function.update] using aa.head_eq.symm)
    (by simpa [m,initial,Program.start,show program.port 1=(1 : Fin 10) from rfl] using bb.head_eq.symm)
    (regs 2 (by decide) (by decide)) (regs 3 (by decide) (by decide)) dis orderL orderR
  have lh := aa.values
  have rh := bb.values
  rw [lh,rh] at hull
  have nv : out.length ≤ I.left.length+I.right.length := by
    have sorted := upperChain_increasing I.points
    change I.visible.Pairwise _ at sorted
    change out.map Cell.point=I.visible at hull
    have nd : (out.map Cell.point).Nodup := hull ▸ sorted.imp (fun lt e => lt.ne (congrArg Prod.fst e))
    have sub : (out.map Cell.point).toFinset ⊆ I.points := by
      intro p mem
      have present := List.mem_toFinset.mp mem
      rw [hull] at present
      exact upperVertices_subset _ (mem_upperChain.mp present)
    have card := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup nd,List.length_map] at card
    exact card.trans ((Finset.card_union_le ..).trans (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))
  have la : A.length=I.left.length := by simpa using congrArg List.length lh
  have lb : B.length=I.right.length := by simpa using congrArg List.length rh
  have ah : a.state.heap.keys.card ≤ 2*I.left.length := by simpa [Program.blank] using aa.size
  have bh := bb.size
  change m.heap.keys.card ≤ _ at bh
  have owned (q : Cell) (h : q ∈ out) : (q.point,q.base) ∈ a.bases ∨ (q.point,q.base) ∈ b.bases := by
    rw [←aa.bases,←bb.bases]
    exact (List.mem_append.mp (ownership h)).imp (fun ha => List.mem_map_of_mem (f:=fun c : Cell => (c.point,c.base)) ha)
      (fun hb => List.mem_map_of_mem (f:=fun c : Cell => (c.point,c.base)) hb)
  exact ⟨res,A,B,out,run,report,hull,fun q h => read_cell chain h,owned,aa.bases,bb.bases,aa.head_eq,bb.head_eq,ownership,lh,rh,dis,left,right,chain,rewound,
    by omega,by omega,by rw [keys]; omega⟩

end DCH.Merger.Physical.StaticCreate

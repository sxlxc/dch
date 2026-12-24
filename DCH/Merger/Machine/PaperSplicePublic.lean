module

public import DCH.Merger.Machine.PaperSpliceStage
public import DCH.Merger.Machine.ReplacePublicCreate
public import DCH.Merger.Machine.ReplaceReturn
public import DCH.Merger.Machine.PacketOwnership
import Mathlib.Tactic

/-! The public caller supplies a locator and a replacement list. Decode
the actual packet in the wide register machine, execute capture and source
removal, and expose the return interface with its saved public guards. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation
open BridgeCode TwoSource
open scoped Classical

def entryStore (P : Routine R F) (s : P.machine.State) (addr : ℕ) (L : List Point) (reuse : Point→Option ℕ) : Mem :=
  let a := (interface P).marshalUsing s reuse L
  let t := (interface P).start a.state P.first (.ptr addr) a.head
  ⟨t.reg,t.heap⟩

set_option maxRecDepth 8000 in
theorem public_packet_at (P : Routine R F) (d : Bool) (s : P.machine.State) (I : Inputs) (p : Point) (L : List Point)
    (A B : List Cell) (loc : Point→ℕ) (ready : EntryImage s.heap I loc (fun g => cells g A B))
    {dir l r es} {regs : Fin 10→Word} (old : Ready ⟨regs,s.heap⟩ I dir l r A B es)
    (agree : ∀q∈(A++B).map Cell.point,locate es q=loc q)
    (legal : LegalReplace I d p L) (reuse : Point→Option ℕ)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf A B).owns I q i)
    (atlas : Capture.Atlas I (fun g => cells g A B)) (room : Point→Bool→ℕ) (arcs : atlas.Stored s.heap loc room) :
    let entry := entryStore P s (loc p) L reuse
    ∃ xs,PacketView ⟨regs,s.heap⟩ entry I dir l r A B es p L xs ((interface P).marshalUsing s reuse L).bases ∧
      entry.size≤s.heap.keys.card+2*L.length ∧ Doubly s.heap (I.visible.map (locate es)) ∧
      atlas.Stored s.heap (locate es) room ∧ ∀q∈I.visible,locate es q=loc q := by
  let b : Creation.program.machine.State := ⟨createStart,regs,s.heap⟩
  let m : Memory := ⟨regs,s.heap⟩
  have table : Ready m I dir l r A B es := old
  let wide := (interface P).marshalUsing s reuse L
  let entry := entryStore P s (loc p) L reuse
  have match_ := marshal_wide P b s rfl reuse L
  obtain ⟨xs,dec⟩ := decode_packet (code:=createCode) (entry:=createStart) b reuse L (by
    intro q hq i has
    obtain ⟨g,member,bid⟩ := policy q hq i has
    obtain ⟨z,mem,rfl⟩ := table.find member
    have same := (table.base_id mem).symm.trans bid
    obtain ⟨row,lk,x,y⟩ := (Retained.payload_old table (Retained.side_in (d:=g) mem)).2
    exact ⟨row,same ▸ lk,x,y⟩)
  have atHeap : ((standard createCode createStart).marshalUsing b reuse L).state.heap=entry.heap := match_.1
  have srcMem (q : Point) (hq : q∈I.visible) : q∈(A++B).map Cell.point := by
    have un := upperVertices_subset _ (mem_upperChain.mp hq)
    simpa [Inputs.points,←table.left,←table.right] using un
  have atp : loc p=locate es p := (agree p (srcMem _ legal.exposed)).symm
  have initial : PacketView m entry I dir l r A B es p L xs wide.bases := by
    refine ⟨table,dec.values,dec.bases.trans match_.2.2,atHeap ▸ dec.chain,atHeap ▸ dec.old,dec.fresh,
      fun q h => atHeap ▸ dec.spare q h 5 (by decide) (by decide),?_,atp ▸ rfl,?_⟩
    · intro q h hdr
      have prior : q.base∈s.heap.keys := Retained.root_live table hdr
      have pair : (q.point,q.base)∈wide.bases := (dec.bases.trans match_.2.2) ▸ List.mem_map_of_mem (f:=fun z : Cell => (z.point,z.base)) h
      have reused_ := Native.reused (interface P) s reuse L pair prior
      obtain ⟨g,mem,bid⟩ := policy q.point (dec.values ▸ List.mem_map_of_mem (f:=Cell.point) h) q.base reused_
      obtain ⟨z,zmem,pt⟩ := table.find mem
      have same : z.base=q.base := (table.base_id zmem).symm.trans (pt ▸ bid)
      exact table.reserved hdr (List.mem_append_right _ (same ▸ List.mem_map_of_mem (f:=Cell.base) (Retained.side_in (d:=g) zmem)))
    · change wide.head=head xs;exact (dec.head_eq.trans match_.2.1).symm
  have all : I.visible.map (locate es)=I.visible.map loc := List.map_congr_left fun q hq => agree q (srcMem q hq)
  have shown : Doubly m.heap (I.visible.map (locate es)) := all ▸ ready.neighbors
  have indexed : atlas.Stored m.heap (locate es) room := by
    refine ⟨fun g q h => ?_,fun g q h => ?_⟩
    · rw [agree q.point (List.mem_map_of_mem (Retained.side_in h))];exact arcs.slots g q h
    · rw [agree q.point (List.mem_map_of_mem (Retained.side_in h))];exact arcs.backlink g q h
  have size : entry.size≤s.heap.keys.card+2*L.length := by
    change entry.heap.keys.card≤_;rw [←atHeap];exact dec.size
  exact ⟨xs,initial,size,shown,indexed,fun q h => agree q (srcMem q h)⟩

set_option maxRecDepth 8000 in
theorem public_splice_at (P : Routine R F) (d : Bool) (s : P.machine.State) (I : Inputs) (p : Point) (L : List Point)
    (A B : List Cell) (loc : Point→ℕ) (ready : EntryImage s.heap I loc (fun g => cells g A B))
    {dir l r es} {regs : Fin 10→Word} (old : Ready ⟨regs,s.heap⟩ I dir l r A B es)
    (agree : ∀q∈(A++B).map Cell.point,locate es q=loc q)
    (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L)) (reuse : Point→Option ℕ)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf A B).owns I q i)
    (atlas : Capture.Atlas I (fun g => cells g A B)) (room : Point→Bool→ℕ) (arcs : atlas.Stored s.heap loc room)
    (slots : Bool→Point→Bool→Option ℕ) (eqs : EqualityFields s.heap room slots (fun g => cells g A B)) :
    let entry := entryStore P s (loc p) L reuse
    ∃ xs t,(spliceEntry d).Runs entry t (entryTime d L.length) (s.heap.keys.card+3*L.length+4) ∧
      ∃ post : SplicePost s.heap t I d p L dir l r A B es xs slots,
        (∀q∈I.visible,post.loc q=loc q) ∧ Doubly s.heap (I.visible.map post.loc) ∧
        t.size≤s.heap.keys.card+3*L.length+(Capture.bankIds post.bank).length := by
  let entry := entryStore P s (loc p) L reuse
  obtain ⟨xs,initial,size,shown,indexed,aligned⟩ := public_packet_at P d s I p L A B loc ready old agree legal reuse policy atlas room arcs
  obtain ⟨t,run,post,space⟩ := splice_runs initial legal gone ex ex' shown atlas room indexed slots eqs
  have stable q (hq : q∈I.visible) := (post.stable q hq).trans (aligned q hq)
  have same : I.visible.map post.loc=I.visible.map loc := List.map_congr_left stable
  exact ⟨xs,t,run.mono le_rfl (by omega),post,stable,same ▸ ready.neighbors,by omega⟩

set_option maxRecDepth 8000 in
theorem public_splice (P : Routine R F) (d : Bool) (s : P.machine.State) (I : Inputs) (p : Point) (L : List Point)
    (A B : List Cell) (loc : Point→ℕ) (ready : EntryImage s.heap I loc (fun g => cells g A B))
    (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L)) (reuse : Point→Option ℕ)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf A B).owns I q i)
    (atlas : Capture.Atlas I (fun g => cells g A B)) (room : Point→Bool→ℕ) (arcs : atlas.Stored s.heap loc room)
    (slots : Bool→Point→Bool→Option ℕ) (eqs : EqualityFields s.heap room slots (fun g => cells g A B)) :
    let entry := entryStore P s (loc p) L reuse
    ∃ dir l r es xs t,(spliceEntry d).Runs entry t (entryTime d L.length) (s.heap.keys.card+3*L.length+4) ∧
      ∃ post : SplicePost s.heap t I d p L dir l r A B es xs slots,
        (∀q∈I.visible,post.loc q=loc q) ∧ Doubly s.heap (I.visible.map post.loc) := by
  obtain ⟨dir,l,r,es,regs,old,agree⟩ := ready.table
  obtain ⟨xs,t,run,post,stable,shown,_⟩ := public_splice_at P d s I p L A B loc ready old agree legal gone ex ex' reuse policy atlas room arcs slots eqs
  exact ⟨dir,l,r,es,xs,t,run,post,stable,shown⟩

/-- At the repair continuation the caller supplies current incoming bridge
links. Public predecessor/successor guards, numerical ports, and staged
source invariants are recovered from the verified splice execution. -/
theorem SplicePost.report {was t I d p L dir l r A B es xs slots}
    (post : SplicePost was t I d p L dir l r A B es xs slots) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (shown : Doubly was (I.visible.map post.loc))
    (incoming : Incoming t.heap (I.replace d p L) post.loc) :
    let J := I.replace d p L
    let fresh := I.report J
    ∃ res : CallResult (interface reportProgram).machine.State,
      (interface reportProgram).evaluates (reportProgram.state reportProgram.first t) res ∧
      res.output=fresh.map post.loc ∧
      EntryImage res.state.heap J post.loc (fun g => Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ g) ∧
      res.time≤reportCost 0+fresh.length*(emitCost+2+(rowStep.cost+2)) ∧ res.peak≤t.size+fresh.length ∧
      res.state.heap.keys=t.heap.keys ∧ (∀i,read res.state.heap i 0=read t.heap i 0) ∧
      res.state.heap=applyEdits t.heap (stitch (post.guards.left.getLast?.map post.loc) (post.guards.right.head?.map post.loc) (fresh.map post.loc)) ∧
      ∃ regs : Fin 10→Word, Indexed ⟨regs,res.state.heap⟩ J dir l r
        (Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ false)
        (Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ true) post.loc := by
  obtain ⟨m,he,st⟩ := post.staged
  obtain ⟨lo,hi,_,_,_,_,lr,rr,z,nul,emp⟩ := post.ports
  have src : (fun g => if g then Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ true
      else Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ false)=
      (fun g => Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ g) := by funext g;cases g <;> rfl
  rw [←src]
  apply return_removed legal gone post.guards.publicCut t m he st was shown (fun q h f _ => post.fields q h f) incoming lr rr _ _ z nul emp
  · rw [List.getLast?_map] at lo;cases eq : post.guards.left.getLast? <;> simpa [eq,name,Publish.encode] using lo
  · rw [List.head?_map] at hi;cases eq : post.guards.right.head? <;> simpa [eq,name,Publish.encode] using hi

end DCH.Merger.Physical.PaperReplace

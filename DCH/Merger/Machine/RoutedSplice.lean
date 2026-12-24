module

public import DCH.Merger.Machine.HandleFields
import Mathlib.Tactic

/-! Link public union-locator routing, the real source splice, and header
restoration. Both directions share one permanent directory. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

theorem thread_set {h : Storage} {xs : List Cell} {root : ℕ} (src : Thread h root xs)
    (addr : ℕ) (w : Word) (f : Fin 9) (nf : f≠0 ∧ f≠1 ∧ f≠8) : Thread (setField h addr f w) root xs := by
  refine ⟨src.forward.copy (fun _ _ => read_set_other _ _ _ _ _ _ (.inr nf.2.1.symm)),
    src.backward.copy (fun _ _ => read_set_other _ _ _ _ _ _ (.inr nf.2.2.symm)),src.unique,?_⟩
  cases lk : h.lookup addr with
  | none => simpa [setField,lk] using src.cells
  | some r => simpa [setField,lk] using (src.cells.edit lk nf.1 nf.2.1 (.inl nf.2.1) w)

theorem chain_set {h : Storage} {xs : List Cell} (chain : Chain h 1 xs)
    (addr : ℕ) (w : Word) (f : Fin 9) (nf : f≠0 ∧ f≠1) : Chain (setField h addr f w) 1 xs := by
  cases lk : h.lookup addr with
  | none => simpa [setField,lk] using chain
  | some r => simpa [setField,lk] using (chain.edit lk nf.1 nf.2 (.inl nf.2) w)

abbrev routedCode (d : Bool) := Link.thenCode (instruction (route d)) (text_ d) (start d)
abbrev fullCode (d : Bool) := Link.thenCode (routedCode d) (instruction restore) (entry restore 0)
abbrev routeEntry (d : Bool) := Link.left (Fintype.card (Pos restore))
  (Link.left ((program d).machine.labels) (entry (route d) 0))
abbrev restoreExit (d : Bool) := Link.right (Fintype.card (Pos (route d))+(program d).machine.labels) (entry restore 1)

theorem route_splice_detailed (d : Bool) (m : Memory) {dir handle base : ℕ} {headers : Bool → ℕ} {o : Owners}
    {old : Cell} {pre post fresh : List Cell} (directory : Directory m.heap dir headers)
    (fields : Fields m.heap handle base o) (owner : o.atSide d=some old)
    (arg : m.regs 0=.ptr handle) (reg : m.regs 9=.ptr dir) (packet : m.regs 1=head fresh)
    (source : Thread m.heap (headers d) (pre++old::post)) (input : Chain m.heap 1 fresh)
    (apart : (fresh.map Cell.addr).Disjoint (headers d::(pre++old::post).map Cell.addr)) :
    ∃ n : Memory, Trace (withCode (fullCode d)) ⟨routeEntry d,m.regs,m.heap⟩ ⟨restoreExit d,n.regs,n.heap⟩
      (7*fresh.length+30) m.heap.keys.card ∧ Thread n.heap (headers d) (pre++fresh++post) ∧
      n.regs 0=.ptr handle ∧ n.regs 9=.ptr dir ∧ n.heap.keys=m.heap.keys ∧
      FingerTree.Code.read n.heap (headers d) 5=some (.ptr handle) ∧
      ∃ u : Memory, Result d (routed m handle (headers d) old.addr) u (headers d) old.addr (lastAddr pre) (headAddr post) fresh ∧ n.heap=u.heap := by
  let z := routed m handle (headers d) old.addr
  obtain ⟨prefix_,ptrOld,packet',hdr,remember,dd,_⟩ := route_run m dir handle base headers o d old reg arg directory fields owner
  have src : Thread z.heap (headers d) (pre++old::post) := thread_set source _ _ 5 (by decide)
  have rows : Chain z.heap 1 fresh := chain_set input _ _ 5 (by decide)
  obtain ⟨prev,after⟩ := src.neighbors
  have ll : (lastAddr pre).getD (headers d) ∈z.heap.keys := maybeLive src (fun _ hi => by
    rw [List.map_append]; exact List.mem_append_left _ (lastAddr_mem hi))
  have rr : (headAddr post).getD (headers d) ∈z.heap.keys := maybeLive src (fun _ hi => by
    rw [List.map_append,List.map_cons]; exact List.mem_append_right _ (.tail _ (headAddr_mem hi)))
  obtain ⟨u,splice,res⟩ := SourceSplice.run d z (headers d) old.addr _ _ fresh ptrOld (packet'.trans packet) hdr prev after rows ll rr
  have chain := src.replace rows apart res
  obtain ⟨parent,handle'⟩ := header_survives res (dd.parent d) remember
  have end_ := restore_run u res.header parent handle'
  have a0 := halt (route d) (b:=1) (by simp [route]) (by simp [route]) z
  have joined := Link.sequence_runs (start d) prefix_ splice a0 rfl rfl rfl
  have sf : text_ d (final_ d)=.halt := by
    rw [text_,final_,Link.right_code]
    have st := halt SourceSplice.blocks (b:=9) rfl rfl u
    change instruction SourceSplice.blocks (entry SourceSplice.blocks 9)=.halt at st
    rw [st]; rfl
  have stop : routedCode d (Link.right (Fintype.card (Pos (route d))) (final_ d))=.halt := by
    rw [routedCode,Link.right_code,sf]; rfl
  have all := Link.sequence_runs (entry restore 0) joined end_ stop rfl rfl rfl
  have keys : z.heap.keys=m.heap.keys := set_keys ..
  let n : Memory := ⟨Function.update (Function.update u.regs 0 (.ptr handle)) 9 (.ptr dir),u.heap⟩
  refine ⟨n,all.weaken (by omega) ?_,chain,by simp [n,Function.update],by simp [n],res.keys.trans keys,handle',u,res,rfl⟩
  change max (max (max (max m.heap.keys.card z.heap.keys.card) z.heap.keys.card) u.heap.keys.card) u.heap.keys.card≤m.heap.keys.card
  simp [res.keys,keys]

theorem route_splice (d : Bool) (m : Memory) {dir handle base : ℕ} {headers : Bool → ℕ} {o : Owners}
    {old : Cell} {pre post fresh : List Cell} (directory : Directory m.heap dir headers)
    (fields : Fields m.heap handle base o) (owner : o.atSide d=some old)
    (arg : m.regs 0=.ptr handle) (reg : m.regs 9=.ptr dir) (packet : m.regs 1=head fresh)
    (source : Thread m.heap (headers d) (pre++old::post)) (input : Chain m.heap 1 fresh)
    (apart : (fresh.map Cell.addr).Disjoint (headers d::(pre++old::post).map Cell.addr)) :
    ∃ n : Memory, Trace (withCode (fullCode d)) ⟨routeEntry d,m.regs,m.heap⟩ ⟨restoreExit d,n.regs,n.heap⟩
      (7*fresh.length+30) m.heap.keys.card ∧ Thread n.heap (headers d) (pre++fresh++post) ∧
      n.regs 0=.ptr handle ∧ n.regs 9=.ptr dir ∧ n.heap.keys=m.heap.keys ∧
      FingerTree.Code.read n.heap (headers d) 5=some (.ptr handle) := by
  obtain ⟨n,walk,src,r0,r9,keys,remember,_⟩ := route_splice_detailed d m directory fields owner arg reg packet source input apart
  exact ⟨n,walk,src,r0,r9,keys,remember⟩

end DCH.Merger.Physical.SharedHandle

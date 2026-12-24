module

public import DCH.Merger.Machine.RebaseThread
public import DCH.Merger.Machine.SoloPublic
public import DCH.Merger.Machine.BranchCode
import Mathlib.Tactic

/-! Public return from the retained-coordinate branch. The persistent
locator itself survives even when the caller supplies a new base at
the same coordinates. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SoloRetained
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Rebase

def prepare (b : Fin 2) : Block (Fin 2) := if b=0 then ⟨[.clear 7],.go 1⟩ else ⟨[],.stop⟩
abbrev text_ := Link.thenCode (instruction prepare) (instruction Rebase.blocks) (entry Rebase.blocks 0)
abbrev start := Link.left (Fintype.card (Pos Rebase.blocks)) (entry prepare 0)
abbrev program := standard text_ start

theorem size {h : Storage} {q x : Cell} (old : HasPayload h q) (fresh : HasPayload h x) :
    (renew h q x none).keys.card + (if q.base=x.base then 1 else 2)=h.keys.card := by
  have live (v : Cell) (p : HasPayload h v) : v.addr∈h.keys := by
    obtain ⟨_,lk,_⟩ := fetch p.1; exact Finmap.mem_of_lookup_eq_some lk
  have card := Finset.card_erase_add_one (live _ fresh)
  by_cases eq : q.base=x.base
  · simp [renew,keepBase,eq,Finmap.keys_erase,set_keys,card]
  · obtain ⟨_,lk,_,_⟩ := old.2
    have alive : q.base∈h.keys.erase x.addr := Finset.mem_erase.mpr ⟨base_not_shell old.2 fresh,Finmap.mem_of_lookup_eq_some lk⟩
    have card' := Finset.card_erase_add_one alive
    simp [renew,keepBase,eq,Finmap.keys_erase,set_keys]; omega

theorem run (m : Memory) (root : ℕ) (pre post : List Cell) (q x : Cell)
    (src : Thread m.heap root (pre++q::post)) (fresh : HasPayload m.heap x) (same : x.point=q.point)
    (sep : x.addr∉root::(pre++q::post).map Cell.addr) (uniq : ((pre++q::post).map Cell.point).Nodup)
    (p : m.regs 0=.ptr q.addr) (a : m.regs 1=.ptr x.addr) (hdr : m.regs 9=.ptr root) :
    ∃ r : CallResult program.machine.State, program.evaluates ⟨start,m.regs,m.heap⟩ r ∧ r.output=[] ∧
      Thread r.state.heap root (pre++withBase q x::post) ∧ r.state.reg 9=.ptr root ∧
      r.time≤12 ∧ r.peak≤m.heap.keys.card ∧
      r.state.heap.keys.card + (if q.base=x.base then 1 else 2)=m.heap.keys.card := by
  have old := Chain.hasPayload src.cells (List.mem_append_right _ (List.mem_cons_self (a:=q) (l:=post)))
  let n := m.set 7 .nil
  have begin_ := block prepare (b:=0) (dst:=1) (m:=m) (n:=n) rfl rfl
  have body := Rebase.run n q x none old fresh (by simp [n,Memory.set,Function.update,p])
    (by simp [n,Memory.set,Function.update,a]) (by simp [n,Memory.set,ptr])
  have path := Link.sequence_runs (entry Rebase.blocks 0) begin_ body (halt prepare (b:=1) rfl rfl n) rfl rfl rfl
  let result := Rebase.output n q x none
  let last := Link.liftState text_ (Link.right _) (Rebase.At 3 result)
  have stop := halt Rebase.blocks (b:=3) rfl rfl result
  change instruction Rebase.blocks (entry Rebase.blocks 3)=.halt at stop
  have end_ : program.machine.code last.pc=.halt := by change text_ (Link.right _ (entry Rebase.blocks 3))=.halt; rw [text_,Link.right_code,stop]; rfl
  have bounded : Trace program.machine ⟨start,m.regs,m.heap⟩ last 12 m.heap.keys.card := by
    apply path.weaken
    · simp [prepare]
    · simp [prepare,Op.allocations,n,Memory.set,Flow.state]
  obtain ⟨c,lc,pk⟩ := bounded.call end_
  let r : CallResult program.machine.State := ⟨last,[],c.time,c.space⟩
  refine ⟨r,⟨last,c,⟨[],?_,.nil,rfl⟩,rfl,rfl⟩,rfl,Rebase.retained src fresh same sep uniq none,?_,lc,pk,size old fresh⟩
  · change Nodes program result.heap (result.regs 2) [] []
    exact (show result.regs 2=.nil by simp [result,output]) ▸ Nodes.nil
  · change result.regs 9=.ptr root
    simp [result,output,n,Memory.set,Function.update,hdr]

end DCH.Merger.Physical.SoloRetained

module

public import DCH.Merger.Machine.SpliceFields
import Mathlib.Tactic

/-! Link the source replacement instruction sequences on one machine.
The source predecessor, successor and replacement head are obtained
from the public arguments. The only persistent register is its header. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SourceSplice
open PointerMachine FingerTree.Code FingerTree.Code.Flow

def setup (b : Fin 2) : Block (Fin 2) :=
  if b=0 then ⟨[.clear 2,.copy 0 6,.copy 1 5,.read 0 8 3,.read 0 1 4,.copy 5 0,.copy 3 1],.go 1⟩ else ⟨[],.stop⟩

abbrev setupCode := instruction setup
abbrev rowCode (d : Bool) := instruction (SourceRows.blocks d)
abbrev phase (d : Bool) := Link.thenCode setupCode (rowCode d) (entry (SourceRows.blocks d) 0)
abbrev text_ (d : Bool) := Link.thenCode (phase d) (instruction blocks) (entry blocks 0)
abbrev start (d : Bool) := Link.left (Fintype.card (Pos blocks)) (Link.left (Fintype.card (Pos (SourceRows.blocks d))) (entry setup 0))
abbrev final_ (d : Bool) := Link.right (Fintype.card (Pos setup)+Fintype.card (Pos (SourceRows.blocks d))) (entry blocks 9)
abbrev program (d : Bool) := standard (text_ d) (start d)

def saved (m : Memory) (old : ℕ) (current left right : Word) : Memory :=
  {m with regs:=Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update m.regs 2 .nil) 6 (.ptr old)) 5 current) 3 left) 4 right) 0 current) 1 left}

theorem setup_run (m : Memory) (old : ℕ) (current left right : Word) (pointer : m.regs 0=.ptr old) (packet : m.regs 1=current)
    (prev : FingerTree.Code.read m.heap old 8=some left) (next : FingerTree.Code.read m.heap old 1=some right) :
    Trace (machine setup) (state setup (entry setup 0) m) (state setup (entry setup 1) (saved m old current left right)) 8 m.heap.keys.card := by
  obtain ⟨row,lk,a⟩ := fetch prev
  have b : row 1=right := by simpa [FingerTree.Code.read,lk] using next
  have run := block setup (b:=0) (dst:=1) (m:=m) (n:=saved m old current left right)
    (by simp [setup,saved,runOps,Op.apply,Function.update,pointer,packet,lk,a,b]) rfl
  simpa [setup,Op.allocations] using run

structure Result (d : Bool) (m n : Memory) (root old : ℕ) (prev after : Option ℕ) (xs : List Cell) : Prop where
  written : ∃ h, SourceRows.Frame m.heap h xs ∧ SourceRows.Rows h d (ptr prev) xs ∧ n.heap=linked h root prev after xs
  keys : n.heap.keys=m.heap.keys
  predecessor : n.regs 3=ptr prev
  successor : n.regs 4=ptr after
  removed : n.regs 6=.ptr old
  first : n.regs 7=firstWord xs after
  last : n.regs 1=lastWord prev xs
  header : n.regs 9=.ptr root

/-- The detached old shell remains readable, preserving its two union
neighbors for certificate repair. The operation allocates no cells. -/
theorem run (d : Bool) (m : Memory) (root old : ℕ) (prev after : Option ℕ) (xs : List Cell)
    (pointer : m.regs 0=.ptr old) (packet : m.regs 1=head xs) (hdr : m.regs 9=.ptr root)
    (before : FingerTree.Code.read m.heap old 8=some (ptr prev)) (next : FingerTree.Code.read m.heap old 1=some (ptr after))
    (fresh : Chain m.heap 1 xs) (ll : prev.getD root ∈ m.heap.keys) (rr : after.getD root ∈ m.heap.keys) :
    ∃ n : Memory, Trace (program d).machine ⟨start d,m.regs,m.heap⟩ ⟨final_ d,n.regs,n.heap⟩ (7*xs.length+21) m.heap.keys.card ∧
      Result d m n root old prev after xs := by
  let s := saved m old (head xs) (ptr prev) (ptr after)
  have intro_ := setup_run m old _ _ _ pointer packet before next
  obtain ⟨z,walk,frame,rows,_,last,keep⟩ := SourceRows.walk_state d xs (ptr prev) s fresh
    (by simp [s,saved,Function.update]) (by simp [s,saved]) (by simp [s,saved,Function.update])
  have left : z.regs 3=ptr prev := by rw [keep 3 (by decide)]; simp [s,saved,Function.update]
  have right : z.regs 4=ptr after := by rw [keep 4 (by decide)]; simp [s,saved,Function.update]
  have rootReg : z.regs 9=.ptr root := by rw [keep 9 (by decide)]; simp [s,saved,Function.update,hdr]
  have oldReg : z.regs 6=.ptr old := by rw [keep 6 (by decide)]; simp [s,saved,Function.update]
  have cur : z.regs 5=head xs := by rw [keep 5 (by decide)]; simp [s,saved,Function.update]
  have zero : z.regs 2=.nil := by rw [keep 2 (by decide)]; simp [s,saved,Function.update]
  rw [lastFrom_eq] at last
  have keys : z.heap.keys=m.heap.keys := frame.keys
  have memLast : ∀ i∈lastAddr xs, i∈z.heap.keys := by
    intro i hi
    rw [keys]
    obtain ⟨q,hq,eq⟩ : ∃ q, xs.getLast?=some q ∧ q.addr=i := by simpa [lastAddr] using hi
    exact eq ▸ fresh.live _ (List.mem_map_of_mem (f:=Cell.addr) (List.mem_of_getLast? hq))
  let n : Memory := ⟨Function.update z.regs 7 (firstWord xs after),linked z.heap root prev after xs⟩
  have finish := attach z root prev after xs cur last left right zero rootReg memLast (keys ▸ ll) (keys ▸ rr)
  have mid := Link.sequence_runs (entry (SourceRows.blocks d) 0) intro_ walk (halt setup (b:=1) rfl rfl s) rfl rfl rfl
  have stop : phase d (Link.right _ (entry (SourceRows.blocks d) 2))=.halt := by
    rw [phase,Link.right_code]
    have done_ := halt (SourceRows.blocks d) (b:=2) rfl rfl z
    change rowCode d (entry (SourceRows.blocks d) 2)=.halt at done_
    rw [done_]; rfl
  have whole := Link.sequence_runs (entry blocks 0) mid finish stop rfl rfl rfl
  refine ⟨n,?_,⟨z.heap,frame,rows,rfl⟩,(linked_keys ..).trans keys,?_,?_,?_,?_,?_,?_⟩
  ·
    apply whole.weaken (by omega)
    change max (max (max (max m.heap.keys.card s.heap.keys.card) s.heap.keys.card) z.heap.keys.card) z.heap.keys.card≤m.heap.keys.card
    simp [s,saved,keys]
  all_goals simp [n,Function.update,left,right,oldReg,last,rootReg]

end DCH.Merger.Physical.SourceSplice

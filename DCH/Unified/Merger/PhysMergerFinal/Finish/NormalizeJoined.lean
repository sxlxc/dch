module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeLocal
import Mathlib.Tactic

/-! A join with two occupied outer trees remains a join. Only the unused header words are cleared. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace Normal
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Split)
open FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem Row
open FingerTree24SplitJoin (Rep)
open SplitterFast DisjointCoreCreate
open Splitter.Full (Side protect overlay protect_runs flip_runs)
open scoped Classical
open DisjointCoreTwoPhase (traversal)

variable {s t : Mem} {xs ys zs : List Item} {p q : ℕ} {a g b f h : Rows}
  {es : Entries} {c : ProtectedColoring es.length} {w : Word} {v : Regs}
  {back : Bool} {far credit : ℕ}
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

def eraseJoined := Step.seqList (R:=32) (F:=10) [.write 0 3 27,.write 0 7 27]

theorem joined_runs (rep : Wrapped true JoinedRep (s.reg 0) es c p h)
    (sp : Split s.heap h f) (nil : s.reg 27 = .nil)
    (occupied : ∀ i r, s.reg 0 = .ptr i → h.lookup i = some r → r 0 ≠ .nil ∧ r 4 ≠ .nil) :
    ∃ t g, (eraseJoined.toRoutine 27).Runs s t 3 s.size ∧ Split t.heap g f ∧
      Wrapped true JoinedRep (t.reg 0) es c p g ∧ Safe (t.reg 0) es p g ∧
      ∀ i r, t.reg 0 = .ptr i → g.lookup i = some r → r 0 ≠ .nil ∧ r 4 ≠ .nil := by
  obtain ⟨v,a,head,xs,ys,zs,l,r,k,m,shape,eq,order,valid,bill⟩ := rep
  obtain ⟨i,ptr⟩ := show ∃ i, s.reg 0 = .ptr i from ⟨head.choose,head.choose_spec.1⟩
  have hd : Header true (.ptr i) v a h := ptr ▸ head
  let u := Function.update (Function.update v 6 Word.nil) 10 Word.nil
  have one : Layout u xs ys zs l r k m a :=
    ⟨shape.root,shape.left,shape.right,
      ⟨shape.side.shape,shape.side.left,shape.side.right⟩,shape.cur,shape.dis,shape.pkt⟩
  obtain ⟨read,g,part,header⟩ := changed_head hd rfl sp u
  let t : Mem := ⟨s.reg,s.heap.insert i (snap u true)⟩
  have set : Function.update (Function.update (snap v true) 3 (s.reg 27)) 7 (s.reg 27) =
      snap u true := by rw [nil];funext j;fin_cases j <;> rfl
  have run : (eraseJoined.toRoutine 27).Runs s t 3 s.size := (Step.sound _ _
    (by simp [eraseJoined,Step.seqList,Step.exec,ptr,read,set,t])).1
  have hp : Header true (t.reg 0) u a g := ptr.symm ▸ header
  obtain ⟨local_,targets⟩ := stored_join one (packet_clean shape.pkt) rfl rfl
  refine ⟨t,g,run,part,⟨_,_,hp,xs,ys,zs,l,r,k,m,one,eq,order,valid,bill⟩,
    protected_body hp local_ (eq ▸ targets),?_⟩
  obtain ⟨j,hj,_,rfl⟩ := hp
  intro k r hk lk
  cases hj.symm.trans hk
  rw [Finmap.lookup_insert] at lk
  obtain rfl := Option.some.inj lk
  obtain ⟨l,pt,_,rfl⟩ := head
  exact occupied l (snap v true) pt (Finmap.lookup_insert _)

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish

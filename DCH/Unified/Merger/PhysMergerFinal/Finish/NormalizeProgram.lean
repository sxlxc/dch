module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeRoute
import Mathlib.Tactic

/-! Read the splitter handle and branch on its physical tag and root pointers. -/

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

def read : Micro := .seqList [.const 1 28,.read 0 9 29,.read 0 0 30,.read 0 4 31]
def live := seq (liftCode (read.toRoutine 27))
  (branch 29 28 (liftCode eraseSingle) splitRoute)
def program := seq (liftCode ((Step.clear (R:=32) (F:=10) 27).toRoutine 27))
  (branch 0 27 (liftCode (.skip 32 10)) live)

theorem live_runs {j : Bool} (tree : Wrapped j (body j) (s.reg 0) es c p h)
    (sp : Split s.heap h f) (ne : es ≠ []) (nil : s.reg 27 = .nil) :
    Effort live s es c p f (settleFee+14) := by
  obtain ⟨v,a,⟨i,e,n,rfl⟩,rep⟩ := tree
  let r := snap v j
  have lk : s.heap.lookup i = some r := sp.read (Finmap.lookup_insert _)
  let t := ((((s.put 28 (.scalar 1)).put 29 (r 9)).put 30 (r 0)).put 31 (r 4))
  have run : (read.toRoutine 27).Runs s t 7 s.size :=
    (Step.sound _ _ (by simp +decide [read,Step.seqList,Step.exec,t,Store.put,e,lk])).1
  have ptr : t.reg 0 = .ptr i := by simp +decide [t,Store.put,e]
  have hd : Header j (t.reg 0) v a (a.insert i r) := ⟨i,ptr,n,rfl⟩
  have zero : t.reg 27 = .nil := by simp +decide [t,Store.put,nil]
  have tag : t.reg 29 = .scalar (Full.number j) := rfl
  have one : t.reg 28 = .scalar 1 := rfl
  apply Effort.step (allow:=settleFee+6) _ run rfl (by omega)
  cases j
  · apply Effort.one (allow:=1) _ (tag.trans one.symm) (by omega)
    obtain ⟨u,g,go,post,one,ok⟩ :=
      single_runs (s:=t) (es:=es) (c:=c) (p:=p) ⟨v,a,hd,rep⟩ sp zero
    exact ⟨u,g,p,_,(lifted go).mono le_rfl (by omega),post,
      .inr ⟨rfl,ok,firm_single one,.inr ⟨ne,false,one⟩,fun _ _ => one⟩,by omega⟩
  have diff : t.reg 29 ≠ t.reg 28 := by norm_num [tag,one,Full.number]
  exact (split_runs (s:=t) (es:=es) (c:=c) (p:=p) ⟨v,a,hd,rep⟩ ne sp zero
    ⟨i,r,ptr,Finmap.lookup_insert _,rfl,rfl⟩).two diff le_rfl

def fee := settleFee+17

theorem execute (tree : fastSplitter.closed (s.reg 0) es c p h) (sp : Split s.heap h f) :
    Effort program s es c p f fee := by
  let t := s.put 27 .nil
  have run : ((Step.clear (R:=32) (F:=10) 27).toRoutine 27).Runs s t 1 s.size :=
    (Step.sound _ _ rfl).1
  have eq : t.reg 0 = s.reg 0 := rfl
  have nil : t.reg 27 = .nil := rfl
  apply Effort.step (allow:=settleFee+15) _ run rfl (by unfold fee;omega)
  rcases tree with ⟨empty,es',rfl,rfl⟩|⟨ne,j,rep⟩
  · subst es
    have ptr := eq.trans empty
    apply Effort.one (allow:=1) _ (ptr.trans nil.symm) (by omega)
    have safe : Safe (t.reg 0) [] 0 ∅ :=
      ⟨by simp [ptr],by simp,by simp [Payload.Targets]⟩
    exact ⟨t,∅,0,_,(lifted (Routine.skip_runs t)).mono le_rfl (by omega),sp,
      .inr ⟨rfl,safe,by simp [Firm,ptr],.inl ⟨ptr,rfl,rfl,rfl⟩,fun _ e => (e rfl).elim⟩,by omega⟩
  have top : t.reg 0 ≠ t.reg 27 := by
    obtain ⟨_,_,⟨i,ptr,_⟩,_⟩ := rep
    rw [eq,nil,ptr];simp
  apply Effort.two _ top (show settleFee+14+1 ≤ settleFee+15 from le_rfl)
  exact live_runs (j:=j) (eq.symm ▸ rep) sp ne nil

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish

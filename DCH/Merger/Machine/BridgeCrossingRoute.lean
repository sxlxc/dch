module

public import DCH.Merger.Machine.CertificateCrossingRow
public import DCH.Merger.Machine.BridgeGapOrientation

/-! Route a finite crossing to FindBridge from the four source shells in its
certificate. The sign of the slope determinant selects both facing shells
and, when required, exchanges the two source headers and their bypass lists. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice CertificateDifference
open scoped Classical

namespace CrossingRoute

def order (p : Proposal) : Bool := decide (0≤p.edges.det)

def first (p : Proposal) (rev : Bool) := if rev then p.c else p.a
def last (p : Proposal) (rev : Bool) := if rev then p.b else p.d

def select (rev : Bool) : Code :=
  .seq (assign (.copy (if rev then 12 else 10) 0)) (assign (.copy (if rev then 11 else 13) 1))

def prepare : Code :=
  .seq inputs <| .seq sample <| .seq (evaluation determinant 30) <|
    .branch (.less 30 19) (select false) (.seq exchangeSources (select true))

structure Routed (s t : Mem) (p : Proposal) (rev : Bool) : Prop where
  heap : t.heap=s.heap
  left : t.reg 0=.ptr (first p rev).addr
  right : t.reg 1=.ptr (last p rev).addr
  headers : ∀ g,t.reg (header g)=s.reg (header (routed rev g))
  heads : ∀ g f,t.reg (headReg g f)=s.reg (headReg (routed rev g) f)

private theorem select_run (s : Mem) (p : Proposal) (rev : Bool)
    (lc : s.reg (if rev then 12 else 10)=.ptr (first p rev).addr)
    (rc : s.reg (if rev then 11 else 13)=.ptr (last p rev).addr) :
    ∃ t,(select rev).exec s=some t ∧ t.heap=s.heap ∧
      t.reg 0=.ptr (first p rev).addr ∧ t.reg 1=.ptr (last p rev).addr ∧
      ∀ k : Reg,k≠0 → k≠1 → t.reg k=s.reg k := by
  let t := (s.put 0 (.ptr (first p rev).addr)).put 1 (.ptr (last p rev).addr)
  refine ⟨t,?_,rfl,rfl,rfl,fun k h h' => (Function.update_of_ne h' ..).trans (Function.update_of_ne h ..)⟩
  cases rev <;> simp_all [select,Script.exec,assign,Atom.exec,Assignment.eval,t,Store.put]

theorem prepare_exec_saved (s : Mem) (p : Proposal) (stored : p.Stored s.heap)
    (row : s.reg 36=.ptr p.row) (zero : s.reg 19=.scalar 0) :
    ∃ t, prepare.exec s=some t ∧ Routed s t p (order p) ∧ t.reg 34=s.reg 34 ∧ t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36 ∧ t.reg 37=s.reg 37 := by
  obtain ⟨a,load,ah,cursors,ak⟩ := input_exec p s stored row
  obtain ⟨b,pull,bh,bk,typed⟩ := sample_all p.cells 0 a (ah ▸ stored.data) cursors
  obtain ⟨c,eval,ch,_,value,ck⟩ := evaluation_exec determinant (by decide) 30 (by decide) typed
  have heap : c.heap=s.heap := ch.trans (bh.trans ah)
  have reg (i : Reg) (low : i.val<40) (other : i≠30) : c.reg i=a.reg i := (ck i low other).trans (bk i low)
  have head (i : Bool) : c.reg (header i)=s.reg (header i) := (reg _ (by cases i <;> decide) (by cases i <;> decide)).trans
    (ak _ (by cases i <;> decide))
  have bank (i f : Bool) : c.reg (headReg i f)=s.reg (headReg i f) := (reg _ (by cases i <;> cases f <;> decide)
    (by cases i <;> cases f <;> decide)).trans (ak _ (by cases i <;> cases f <;> decide))
  have sign : c.reg 30=.scalar p.edges.det := value
  have null : c.reg 19=.scalar 0 := (reg 19 (by decide) (by decide)).trans ((ak 19 (by decide)).trans zero)
  have cursor (i : Fin 6) : c.reg (nodeReg i)=.ptr (p.cells i).addr := (reg _ (by change 10+i.val<40;omega)
    (by intro eq;have h := congrArg Fin.val eq;change 10+i.val=30 at h;omega)).trans (cursors.2 i)
  by_cases less : p.edges.det<0
  · obtain ⟨t,run,th,left,right,held⟩ := select_run c p false (cursor 0) (cursor 3)
    refine ⟨t,by simp [prepare,Script.exec,load,pull,eval,Comparison.target,sign,null,less,run],?_⟩
    simp only [order,decide_eq_false less.not_ge]
    refine ⟨⟨th.trans heap,left,right,fun i => (held _ (by cases i <;> decide) (by cases i <;> decide)).trans (head i),
      fun i f => (held _ (by cases i <;> cases f <;> decide) (by cases i <;> cases f <;> decide)).trans (bank i f)⟩,?_,?_,?_,?_⟩
    all_goals exact (held _ (by decide) (by decide)).trans ((reg _ (by decide) (by decide)).trans (ak _ (by decide)))
  · obtain ⟨v,swap,ports,vk⟩ := exchange_sources_frame c
    obtain ⟨t,run,th,left,right,held⟩ := select_run v p true ((vk 12 (by decide)).trans (cursor 2)) ((vk 11 (by decide)).trans (cursor 1))
    refine ⟨t,by simp [prepare,Script.exec,load,pull,eval,Comparison.target,sign,null,less,swap,run],?_⟩
    simp only [order,decide_eq_true (le_of_not_gt less)]
    refine ⟨⟨th.trans (ports.heap.trans heap),left,right,
      fun i => (held _ (by cases i <;> decide) (by cases i <;> decide)).trans ((ports.sources i).trans (head _)),
      fun i f => (held _ (by cases i <;> cases f <;> decide) (by cases i <;> cases f <;> decide)).trans ((ports.bypasses i f).trans (bank _ _))⟩,?_,?_,?_,?_⟩
    all_goals exact (held _ (by decide) (by decide)).trans ((vk _ (by decide)).trans ((reg _ (by decide) (by decide)).trans (ak _ (by decide))))

theorem prepare_exec (s : Mem) (p : Proposal) (stored : p.Stored s.heap)
    (row : s.reg 36=.ptr p.row) (zero : s.reg 19=.scalar 0) :
    ∃ t, prepare.exec s=some t ∧ Routed s t p (order p) := by
  obtain ⟨t,run,ports,_⟩ := prepare_exec_saved s p stored row zero
  exact ⟨t,run,ports⟩

end CrossingRoute
end DCH.Merger.Physical.BridgeCode

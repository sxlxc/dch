module
public import DCH.Unified.Merger.PhysMergerFinal.Provenance.Front
public import DCH.Unified.Merger.PhysMergerFinal.Provenance.Checkpoint
import all DCH.Unified.Merger.PhysMergerFinal.Open
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Entry
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Name Split volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

def Audited (root : ℕ) (I J : Inputs) (K G : Finset Point) (u : Name)
    (b flip : Bool) (p : Point) (xs : List Point) (h f : Heap) (s t : FrontMem) : Prop :=
  ∃ owned ext x data a lo hi rows l r u' vs,
    PostFront root I J K G u u' b flip p xs h f (loaded s) t
      owned ext x data a lo hi rows l r vs ∧
    t.reg (arg 126) = .ptr lo.addr ∧ t.reg (arg 127) = .ptr hi.addr ∧
    ∃ raw y, Edited root I J K G u u' b flip p xs h f (loaded s) y
      owned ext x raw a lo hi rows l r vs ∧ data.lane = raw.lane ∧ data.cuts = raw.cuts ∧
      core (frontBase t) = core (frontBase y)

def AuditedAt (root : ℕ) (I J : Inputs) (K G : Finset Point) (u : Name)
    (b flip : Bool) (p : Point) (xs : List Point) (h f : Heap) (s t : FrontMem) (x : Data) : Prop :=
  ∃ owned ext data a lo hi rows l r u' vs,
    PostFront root I J K G u u' b flip p xs h f (loaded s) t
      owned ext x data a lo hi rows l r vs ∧
    t.reg (arg 126) = .ptr lo.addr ∧ t.reg (arg 127) = .ptr hi.addr ∧
    ∃ raw y, Edited root I J K G u u' b flip p xs h f (loaded s) y
      owned ext x raw a lo hi rows l r vs ∧ data.lane = raw.lane ∧ data.cuts = raw.cuts ∧
      core (frontBase t) = core (frontBase y)

variable {D : Directory} {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s : FrontMem}

theorem audited_runs_at {x : Data} (at_ : SpineCore.AtView D root I K u k h x p)
    (edit : PerturbedEdit I K b p xs J G flip)
    (guards : EditGuardsAt x root u h I J K G b flip p xs)
    (sp : Split s.heap h f) (ptr : s.reg (arg 0) = .ptr (u p)) (top : s.reg (arg 9) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (arg 1)) flip xs) :
    ∃ t, (enter flip).Runs s t (workFront flip xs + 4) (frontPeak I xs f) ∧
      AuditedAt root I J K G u b flip p xs h f s t x := by
  let v := s.put (arg 2) (s.reg (arg 0))
  have one := rCopy_runs s (arg 0) (arg 2)
  have two : (rCopy (arg 9) (arg 31)).Runs v (loaded s) 1 v.size := by
    have eq : v.reg (arg 9) = s.reg (arg 9) := by simp +decide [v,Store.put]
    have go := rCopy_runs v (arg 9) (arg 31)
    rw [eq] at go
    exact go
  have loc : (loaded s).reg (arg 2) = .ptr (u p) := by
    simp +decide [loaded,Store.put,ptr]
  have header : (loaded s).reg (arg 31) = .ptr root := by simp [loaded,Store.put,top]
  have packet : (loaded s).reg (arg 1) = s.reg (arg 1) := by simp +decide [loaded,Store.put]
  obtain ⟨mid,owned,ext,data,a,lo,hi,rows,l,r,u',vs,go,post,west,east,proof⟩ :=
    audited_ports_at (s:=loaded s) at_ edit guards sp loc header dir (packet.symm ▸ pkt)
  have run := Routine.seq_runs (arg 19) one (Routine.seq_runs (arg 19) two go)
  have bound : s.size ≤ frontPeak I xs f := go.input_size
  exact ⟨mid,run.mono (by omega) (max_le bound (max_le bound le_rfl)),
    owned,ext,data,a,lo,hi,rows,l,r,u',vs,post,west,east,proof⟩

theorem audited_runs (rep : SpineCoreRep D root I K u k h)
    (edit : PerturbedEdit I K b p xs J G flip)
    (guards : EditGuards root u h I J K G b flip p xs)
    (sp : Split s.heap h f) (ptr : s.reg (arg 0) = .ptr (u p)) (top : s.reg (arg 9) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (arg 1)) flip xs) :
    ∃ t, (enter flip).Runs s t (workFront flip xs + 4) (frontPeak I xs f) ∧
      Audited root I J K G u b flip p xs h f s t := by
  obtain ⟨x,at_⟩ := rep.layout
  obtain ⟨t,go,owned,ext,rest⟩ := audited_runs_at (s:=s)
    ((show SpineCore.AtGraph D root I K u k h x from at_).view p) edit (guards.on x) sp ptr top dir pkt
  exact ⟨t,go,owned,ext,x,rest⟩

end DCH.Unified.Merger.PhysMergerFinal.Entry

namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter
open ColumnRay MergerBands RetireQueue SideQueue Opening TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Finish.Checkpoint

def checkpoint (flip side : Bool) : Halves Width :=
  ⟨(Entry.enter flip).bank FrontWire.N,afterFrontWire (orderedPatch side)⟩

def Built {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
    {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s out : Memory}
    (job : Work root I J K G u b flip p xs h f s out) :=
  ∃ raw y, SpineFront.Edited root I J K G u job.u' b flip p xs h f (Entry.loaded s.base) y
    job.owned job.ext job.x raw job.a job.lo job.hi job.rows job.l job.right job.vs ∧
    job.data.lane = raw.lane ∧ job.data.cuts = raw.cuts ∧
    SpineFront.core (SpineFront.frontBase job.t) = SpineFront.core (SpineFront.frontBase y)

variable {D : Directory} {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s : Memory}

set_option maxRecDepth 4096 in
theorem audited_runs_at {x : Data} (at_ : SpineCore.AtView D root I K u k h x p)
    (edit : PerturbedEdit I K b p xs J G flip)
    (guards : SpineFront.EditGuardsAt x root u h I J K G b flip p xs)
    (sp : Split s.heap h f) (ptr : s.reg (reg 0) = .ptr (u p)) (top : s.reg (reg 9) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (reg 1)) flip xs) :
    let work := rate*(1+xs.length)
    let cap := space*(volume I + xs.length) + f.keys.card
    ∃ out, (program flip b).Runs s out work cap ∧ SweepAudit (program flip b) s out work cap ∧
      ∃ job : Work root I J K G u b flip p xs h f s out, job.x = x ∧ Built job ∧
        Trace (checkpoint flip b) s (job.t.extend s.extra) out work cap := by
  intro work cap
  obtain ⟨t,go,owned,ext,data,a,lo,hi,rows,l,r,u',vs,post,west,east,proof⟩ :=
    Entry.audited_runs_at (s:=s.base) at_ edit guards sp ptr top dir pkt
  have legal := edit.pivot.2.2.2
  obtain ⟨v,y,z,hist,m,gone,g,o,q,j,run,_,rel,sp',pad,part,pins,keys,nd,queue,bill,spec⟩ :=
    frontOrderedPatch_runs post legal
  obtain ⟨_,e,_,eq,_,_,_,order,_⟩ := spec.exists
  have charge := order.bill
  rw [eq] at charge
  rw [charge] at bill
  have first := (Entry.enter flip).bank_runs s.extra go
  rw [Store.extend_base] at first
  have last := afterFrontWire_runs post legal west east s.extra run
  have full : (program flip b).Runs s (result t v y z) work cap :=
    (Routine.seq_runs (reg 19) first last).mono (total_time (a:=FrontWire.N) (d:=TaggedBuild.rate) (SpineFront.front_budget flip xs) (by omega))
      ((max_le (Nat.le_add_right ..) (Nat.add_le_add_right go.output_size _)).trans (peak I xs f))
  refine ⟨_,full,sweep_audit full,⟨t,owned,ext,x,data,a,lo,hi,rows,l,r,u',vs,post,
    v,y,z,hist,m,gone,g,o,q,rfl,west,east,rel,sp',pad,by omega,part,pins,keys,nd,queue,spec⟩,rfl,proof,?_⟩
  exact (Trace.mk first last).mono
    (total_time (a:=FrontWire.N) (d:=TaggedBuild.rate) (SpineFront.front_budget flip xs) (by omega))
    ((max_le (Nat.le_add_right ..) (Nat.add_le_add_right go.output_size _)).trans (peak I xs f))

theorem audited_runs (rep : SpineCore.SpineCoreRep D root I K u k h)
    (edit : PerturbedEdit I K b p xs J G flip)
    (guards : SpineFront.EditGuards root u h I J K G b flip p xs)
    (sp : Split s.heap h f) (ptr : s.reg (reg 0) = .ptr (u p)) (top : s.reg (reg 9) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (reg 1)) flip xs) :
    let work := rate*(1+xs.length)
    let cap := space*(volume I + xs.length) + f.keys.card
    ∃ out, (program flip b).Runs s out work cap ∧ SweepAudit (program flip b) s out work cap ∧
      ∃ job : Work root I J K G u b flip p xs h f s out, Built job ∧
        Trace (checkpoint flip b) s (job.t.extend s.extra) out work cap := by
  obtain ⟨x,at_⟩ := rep.layout
  obtain ⟨y,go,check,job,_,rest⟩ := audited_runs_at (s:=s)
    ((show SpineCore.AtGraph D root I K u k h x from at_).view p) edit (guards.on x) sp ptr top dir pkt
  exact ⟨y,go,check,job,rest⟩

end DCH.Unified.Merger.PhysMergerFinal.Start

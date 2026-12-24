module
public import DCH.Unified.Merger.PhysMergerFinal.Classified
import all DCH.Unified.Merger.PhysMergerFinal.SingleQueue
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out}

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (volume)
open Probe (TableMem Count pos)

theorem Probe.Reading.reject {y : TableMem} (table : Probe.Reading w y)
    {z : SiteData} (mem : z ∈ stream false w.hist) :
    ∃ i : Fin 24, w.sites[i.val]? = some z ∧
      (∀ east, w.Decides z east (y.extra (pos east i))) ∧
      ((y.extra (pos false i) = .nil ∨ y.extra (pos true i) = .nil) →
        ∀ᶠ τ in levels,
          let S := ((painted τ J G).side (!b)).toFinset
          let T := ((painted τ J G).side b).toFinset
          let H := w.x.family τ b
          ¬ ∃ job : Refine.Job S T H, job.z = z ∧ Refine.Pending w.data (!b) τ job) := by
  obtain ⟨i,addr,decision⟩ := table z mem
  refine ⟨i,addr,decision,?_⟩
  intro lost
  filter_upwards [w.ordered,decision false,decision true] with τ input west east
  obtain ⟨e,_⟩ := input
  obtain ⟨⟨l,lo,⟨a⟩⟩,left⟩ := west
  obtain ⟨⟨r,hi,⟨d⟩⟩,right⟩ := east
  apply Cursor.inverted_no_pending e.fr.oldGP e.fr.oldDis e.fr.gp e.fr.dis lo hi a d
  rcases lost with lft|rgt
  · left
    rw [(left _ lo).2 a,ite_eq_left lft]
    decide
  right
  rw [(right _ hi).2 d,ite_eq_left rgt]
  decide

set_option maxRecDepth 4096 in
/-- Run the whole classified edit on a singleton created by the public
initializer. One of the actual output registers signals a vanished
lower crossing. No pending job on the new chain can use that site. -/
theorem singleton_flag (p : Point) :
    ∃ (d : Directory) (r k : ℕ) (u : Name) (h f : Heap) (s y : TableMem)
      (out : Memory) (job : Work r (single p) ⟨[],[]⟩ ∅ ∅ u true false p [] h f
        (initialState s).base out),
      Ready d r (single p) ∅ u k h ∧ Split s.heap h f ∧
      s.reg (editArg 0) = .ptr (u p) ∧ s.reg (editArg 9) = .ptr r ∧
      DirStored10 d f (single p).points ∧ Supplied d f (s.reg (editArg 1)) false [] ∧
      (beginEdit false true).Runs s y (editRate*(1+([] : List Point).length))
        (editSpace*(volume (single p)+([] : List Point).length) + f.keys.card) ∧
      ∃ i : Fin 24, ∃ z ∈ stream false job.hist, job.sites[i.val]? = some z ∧
        z.lo.kind = .equality ∧ y.extra (pos false i) = .nil ∧
        ∀ᶠ τ in levels,
          let S := (painted τ ⟨[],[]⟩ ∅).left.toFinset
          let T := (painted τ ⟨[],[]⟩ ∅).right.toFinset
          ¬ ∃ j : Refine.Job S T (job.x.family τ true), j.z = z ∧ Refine.Pending job.data false τ j := by
  obtain ⟨d,r,k,u,h,f,a,rep,sp,ptr,top,dir,pkt⟩ := ready_single p
  let s : TableMem := ((((a.extend (fun _ : Fin 1 => Word.nil)).extend
    (fun _ : Fin 3 => Word.nil)).extend (fun _ : Fin 1 => Word.nil)).extend
    (fun _ : Fin R_tp => Word.nil)).extend (fun _ : Fin Count => Word.nil)
  have initial : initialState s = a := by simp [initialState,s]
  have arg (j : Fin 140) : s.reg (editArg j) = a.reg (cursorArg j) :=
    congrArg (fun x : CursorMem => x.reg (cursorArg j)) initial
  obtain ⟨y,_,out,job,go,_,_,_,_,bits⟩ := beginEdit_runs (s:=s) rep (single_delete p) sp
    ((arg 0).trans ptr) ((arg 9).trans top) (by simpa using dir) ((arg 1).symm ▸ pkt)
  obtain ⟨z,mem,kind,hit⟩ := job.singleton_incident
  obtain ⟨i,slot,answers,lost⟩ := bits.reject mem
  have flag := job.singleton_nil mem hit kind (answers false)
  exact ⟨d,r,k,u,h,f,s,y,out,job,rep,sp,(arg 0).trans ptr,(arg 9).trans top,dir,
    (arg 1).symm ▸ pkt,go,
    i,z,mem,slot,kind,flag,lost (.inl flag)⟩

end DCH.Unified.Merger.PhysMergerFinal.Start

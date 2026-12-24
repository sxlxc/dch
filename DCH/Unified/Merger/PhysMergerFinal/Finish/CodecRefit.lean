module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecSurvey
import Mathlib.Tactic

/-! Identify all incidence records reachable from new contacts and their unchanged crossing sources. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Set Overlay
variable {S T : Finset Point} {o : OwnerRec} {z₀ : SiteData}

open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {A B : Inputs} {q : Point}

open Start.Bridge
open SymbolicBridgeSearch (SymSep SymSepRow)
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {pool : Finset Point} {item : Event} {m n : Mem}

open GuardWindow MergerBands DCH.Merger.Physical
open GuardWindow.Queue (Sound Ticket contact)
variable {answer : SearchResult} {qry : Update.Query}

variable {t : Device} {src dst : Loc}

variable {done_ : Heap}

open Crossing
variable {k₁ k₂ : ℕ} {s t : Whole}

theorem Surveyed.route (w : Surveyed root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂)
    (mv : v ∈ y.all) : ∃ i, Via done_ v i := by
  obtain ⟨d,m⟩ : ∃ d, v ∈ y.lane d :=
    (List.mem_append.mp mv).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  obtain ⟨old,tab,patch,e,phase,lane,_⟩ := w.phase
  obtain ⟨_,_,⟨_,_,_,_,_,link⟩,_,mask,bl,_⟩ := phase.prior
  have oldMem : v ∈ old.lane d := by rw [←lane];exact m
  obtain ⟨_,i,⟨_,rd,ptr,_⟩,record⟩ := link.join.live (link.source oldMem)
  obtain ⟨l,r,eq⟩ := List.append_of_mem m
  obtain ⟨_,_,_,_,lk⟩ := TaggedLane.read (w.ready.guard.1 d) eq
  refine ⟨i.addr,⟨_,lk,rfl⟩,⟨_,(link.unwritten oldMem bl).1.trans
    (mask.read rd),(compress_other (by decide)).trans ptr⟩,?_⟩
  rw [←Finmap.mem_keys,bl.keys,mask.keys]
  exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some record)

structure Refit where
  old : OwnerRec
  l : Loc
  r : Loc
  ll : ℕ
  rr : ℕ
  aa : ℕ
  bb : ℕ

namespace Refit

variable {z : Refit}

def result (z : Refit) := reassigned z.old z.l z.r

structure Paths (z : Refit) (g : Heap) : Prop where
  start : readOwner g z.old
  left : Via g z.l z.ll
  right : Via g z.r z.rr
  before : Via g z.old.leftSrc z.aa
  after : Via g z.old.rightSrc z.bb

def present (z : Refit) (g : Heap) :=
  z.old.addr ∈ g ∧ z.ll ∈ g ∧ z.rr ∈ g ∧ z.aa ∈ g ∧ z.bb ∈ g

theorem Paths.stored (p : Paths z g) : present z g := by
  obtain ⟨_,rd,_⟩ := p.start
  exact ⟨Finmap.mem_of_lookup_eq_some rd,p.left.incident,p.right.incident,
    p.before.incident,p.after.incident⟩

def Good (z : Refit) (x y : Data) (J : Inputs) (G : Finset Point) (v : Loc)
    (d : Bool) (k : ℕ) :=
  byContact x v d = {z.old} ∧
    ∃ l r item answer t, Quartet y z.old l r ∧ Hit y z.old l r z.l z.r J G item ∧
      Answer y z.old l r t item answer ∧ k = PhysMergerImpl.Phase.ticks answer

def args (z : Refit) (d : Bool) (r : Fin WSlate → Word) :=
  r (aux (ownerSlot d)) = .ptr z.old.addr ∧
    r (aux (west d)) = .ptr z.l.node ∧ r (aux (east d)) = .ptr z.r.node

end Refit

def Planned (x y : Data) (J : Inputs) (G : Finset Point) (v : Loc) (d : Bool)
    (reg : Fin WSlate → Word) (k : ℕ) (h : Heap) : Option Refit → Prop
  | none => reg (aux (ownerSlot d)) = .nil ∧ byContact x v d = ∅ ∧ k = 0
  | some z => z.args d reg ∧ z.Paths h ∧ z.Good x y J G v d k

theorem Surveyed.refit (w : Surveyed root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂)
    (slot : Saved x y J G a.pivot d (extraView t) k) :
    ∃ z, Planned x y J G a.pivot d (extraView t) k done_ z := by
  rcases slot with empty|⟨o,ptr,one,⟨l,r,src,dst,item,answer,q,now,hit,found,left,right,cost,_⟩⟩
  · exact ⟨none,empty⟩
  have mem : o ∈ byContact x a.pivot d := by rw [one];simp
  have m : o ∈ DisjointCoreFront.owners x := List.mem_toFinset.mp (Finset.mem_filter.mp mem).1
  obtain ⟨site,ms,own⟩ := List.mem_filterMap.mp m
  obtain ⟨spec,hl,hr⟩ := hit.spec
  have sub : [src,dst,o.leftSrc,o.rightSrc] ⊆ y.all := by
    rw [←hl,←hr];exact spec.members
  obtain ⟨ll,L⟩ := w.route (v:=src) (sub (by simp))
  obtain ⟨rr,R⟩ := w.route (v:=dst) (sub (by simp))
  obtain ⟨aa,A⟩ := w.route (v:=o.leftSrc) (sub (by simp))
  obtain ⟨bb,B⟩ := w.route (v:=o.rightSrc) (sub (by simp))
  exact ⟨some ⟨o,src,dst,ll,rr,aa,bb⟩,⟨ptr,left,right⟩,
    ⟨owner_read w.ready.archive ms own,L,R,A,B⟩,one,l,r,item,answer,q,now,hit,found,cost⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec

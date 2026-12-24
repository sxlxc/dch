module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecRefit
import Mathlib.Tactic

/-! Collect the four incident addresses for each damaged owner before making any writes. -/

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

variable {s t : Slate} {z : Refit} {opt : Option Refit}

abbrev cell (d : Bool) (i : Fin 4) :=
  ask (entryPort (if d then Fin.natAdd 12 i else Fin.castAdd 12 i))

def fetch (d : Bool) : Step WSlate 10 := .seqList [
  .read (aux (ownerSlot d)) 2 (cell d 2),.read (aux (ownerSlot d)) 3 (cell d 3),
  .read (aux (west d)) 7 (cell d 0),.read (aux (east d)) 7 (cell d 1),
  .read (cell d 2) 7 (cell d 2),.read (cell d 3) 7 (cell d 3),
  .read (cell d 0) 6 (cell d 0),.read (cell d 1) 6 (cell d 1),
  .read (cell d 2) 6 (cell d 2),.read (cell d 3) 6 (cell d 3)]

def Refit.places (z : Refit) (d : Bool) (r : Fin WSlate → Word) :=
  r (cell d 0) = .ptr z.ll ∧ r (cell d 1) = .ptr z.rr ∧
    r (cell d 2) = .ptr z.aa ∧ r (cell d 3) = .ptr z.bb

theorem fetch_runs (sp : Split s.heap h f) (args : z.args d s.reg) (paths : z.Paths h) :
    ∃ t, (fetch d |>.toRoutine (aux 6)).Runs s t 19 s.size ∧ t.heap = s.heap ∧
      z.places d t.reg ∧ (∀ i, t.reg (aux i) = s.reg (aux i)) ∧
      (∀ i, t.reg (cell (!d) i) = s.reg (cell (!d) i)) := by
  obtain ⟨slot,left,right⟩ := args
  obtain ⟨⟨_,rd,A,B⟩,⟨⟨_,rl,L⟩,⟨_,rl',ll⟩,_⟩,⟨⟨_,rread,R⟩,⟨_,rr',rr⟩,_⟩,
    ⟨⟨_,ra,P⟩,⟨_,ra',aa⟩,_⟩,⟨⟨_,rb,Q⟩,⟨_,rb',bb⟩,_⟩⟩ := paths
  let y := (((((s.put (cell d 2) (.ptr z.old.leftSrc.node)).put (cell d 3)
    (.ptr z.old.rightSrc.node)).put (cell d 0) (.ptr z.l.addr)).put (cell d 1)
    (.ptr z.r.addr)).put (cell d 2) (.ptr z.old.leftSrc.addr)).put (cell d 3) (.ptr z.old.rightSrc.addr)
  let t := (((y.put (cell d 0) (.ptr z.ll)).put (cell d 1) (.ptr z.rr)).put (cell d 2)
    (.ptr z.aa)).put (cell d 3) (.ptr z.bb)
  have ev : (fetch d).exec s = some t := by
    cases d <;> simp +decide [fetch,Step.seqList,Step.exec,Store.put,slot,left,right,
      sp.read rd,A,B,sp.read rl,L,sp.read rread,R,sp.read ra,P,sp.read rb,Q,
      sp.read rl',ll,sp.read rr',rr,sp.read ra',aa,sp.read rb',bb,t,y]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,?_,?_,?_⟩
  · cases d <;> simp +decide [t,y,Store.put,Refit.places]
  · have dis (i : Fin 7) (j : Fin 4) : aux i ≠ cell d j := by
      intro e; have h := congrArg Fin.val e;change i.val = 7 + _ at h;omega
    exact fun i => by simp [t,y,Store.put,dis]
  intro i
  have dis (j : Fin 4) : cell (!d) i ≠ cell d j := by
    intro e;have h := congrArg Fin.val e
    cases d <;> first | (change 7+(12+i.val) = 7+j.val at h;omega)
                      | (change 7+i.val = 7+(12+j.val) at h;omega)
  simp [t,y,Store.put,dis]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec

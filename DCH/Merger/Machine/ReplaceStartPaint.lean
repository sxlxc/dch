module

public import DCH.Merger.Machine.ReplaceStartAllocate
public import DCH.Merger.Machine.BridgeArchiveWrite

/-! Each job yields two three-pointer writes. The flattened list is
used in the proof only. The loop executes the two writes immediately. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical



namespace Startup
namespace Source
variable {I : Inputs} {h : Storage} {A B : List Cell} {loc : Point→ℕ}
    {room : Point → Bool → ℕ} {ids : List ℕ} {out : Mem}

open Reclaim (Keeps)
namespace Layout
variable {u : Layout} {k : Storage} {j : ℕ} {q : Point}

open Matching
variable {t : Leads} {ms : List Match} {v : Match} {dir : ℕ} {addr : Tagged→ℕ}
  {z : Tagged} {g : Bool}

abbrev Write := ℕ × Data
def paint (h : Storage) (x : Write) := x.2.paint h x.1

def write (e : Job) (g : Bool) : Write :=
  (if g then e.1.leftFirst else e.1.incoming,e.2.payload g)

def pair (e : Job) := [write e true,write e false]

/-- Read the ticket and both edges, compare their slopes, write
six pointers, test for the end of the list and advance. -/
def deposit (h : Storage) : List Job → TimeM ℕ Storage
  | [] => do TimeM.tick 1; pure h
  | e::es => do
    TimeM.tick 35
    deposit (paint (paint h (write e true)) (write e false)) es

theorem deposit_spec (h : Storage) (jobs : List Job) :
    (deposit h jobs).ret=(jobs.flatMap pair).foldl paint h ∧
    (deposit h jobs).time=35*jobs.length+1 := by
  induction jobs generalizing h with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    rw [deposit]
    simp only [TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,List.flatMap_cons,List.foldl_append,
      List.length_cons, (ih _).1,(ih _).2]
    exact ⟨rfl,by omega⟩

variable {ws : List Write} {i : ℕ} {f : Fin 9} {x : Data}

def Live (h : Storage) (ws : List Write) := ∀e∈ws,e.1∈h.keys

theorem paint_keys (h : Storage) (ws : List Write) : (ws.foldl paint h).keys=h.keys := by
  induction ws generalizing h with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons,ih,paint,Data.paint_keys]

theorem Live.tail {e : Write} (a : Live h (e::ws)) : Live (paint h e) ws := by
  intro b m
  rw [paint,Data.paint_keys]
  exact a b (.tail _ m)

theorem Live.frame (a : Live h ws)
    (miss : (∀e∈ws,i≠e.1) ∨ (f≠0 ∧ f≠1 ∧ f≠2)) :
    read (ws.foldl paint h) i f=read h i f := by
  induction ws generalizing h with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons]
    refine (ih a.tail (miss.imp_left (fun all_ b m => all_ b (.tail _ m)))).trans ?_
    exact e.2.paint_frame (a _ List.mem_cons_self)
      (miss.imp_left (fun all_ => all_ e List.mem_cons_self))

theorem Live.hit (a : Live h ws) (at_ : (i,x)∈ws)
    (agree : ∀e∈ws,e.1=i → e.2=x) : (x.atRow i).Stored (ws.foldl paint h) := by
  induction ws generalizing h with
  | nil => cases at_
  | cons e es ih =>
    by_cases later : (i,x)∈es
    · exact ih a.tail later (fun b m => agree b (.tail _ m))
    have no : ∀b∈es,i≠b.1 := by
      intro b m eq
      have same : b=(i,x) := Prod.ext eq.symm (agree b (.tail _ m) eq.symm)
      exact later (same ▸ m)
    obtain rfl := (List.mem_cons.mp at_).resolve_right later
    have seen := x.paint_hit (show i∈h.keys from a _ List.mem_cons_self)
    exact ⟨(a.tail.frame (.inl no)).trans seen.edit,(a.tail.frame (.inl no)).trans seen.keep,
      (a.tail.frame (.inl no)).trans seen.target⟩

theorem Live.safe (a : Live h ws) (pr : ∀e∈ws,u.Private e.1) : u.Protect h (ws.foldl paint h) := by
  intro i _ safe_
  exact keeps_of_reads (fun _ => a.frame (.inl (fun e m eq => safe_ (eq ▸ pr e m))))

end Layout

end Source

end Startup

end DCH.Merger.Physical.PaperReplace

module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutUndoRow
import Mathlib.Tactic

/-! A read-only register bank controls a sweep skipping obsolete and explicitly suppressed shortcut addresses. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open LocalSearch (Clipped Fence)
open CrossingWire (restrictRows restrictRows_lookup QueueRows)
open SymbolicBridgeSearch (SymSepRow TaggedPointRow)
variable {finalHeap phy : Heap} {e : Event} {ys : List Event}

open ArchivePath (Walk)
open BackPrep (FreshSites siteLinkHeap)
open CrossingWire (sideSites)
variable {first : First a target elapsed τ} {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}

open BackChain (Preparation)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}

variable {plan : Plan} {win : Hull.Window} {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}

open SpineFront ArchivePath TaggedLane CutList Extract Crossing Sweep
namespace CutUndo

variable {base old owned beforeHeap ext dst : Heap} {us : List Loc}
  {z : Loc} {lo hi : Loc} {rows : List (Bool × SiteData)} {ls rg : List ℕ}
  {mk : Anchors} {s₀ : SpineFront.Machine} {ws : Port → Word}

open FingerTree24Mut (Step)

variable {c : Cut} {m n : Store 80 10} {id : Fin 24}

variable {is : List (Fin 24)} {zs : List SiteData} {z' : SiteData} {reg : Regs}

variable {P Q : Predicate} {j : Fin 10} {addr : ℕ} {site key : Reg} {wrd : Word}
  {js : List (Fin 10)} {a₀ b₀ : Word} {hi_ : Bool}

variable {act : Act} {ops : List Act}

theorem dest_ne (act : Act) : dest act ≠ 3 :=
  (aside act.1 _ (show (3 : Reg).val < 8 by decide)).symm
theorem sender_ne (act : Act) : sender act ≠ 3 :=
  (aside act.1 _ (show (3 : Reg).val < 8 by decide)).symm

def enabled (r : Regs) (act : Act) :=
  r (dest act) ≠ r 0 ∧ r (dest act) ≠ r 7 ∧ r (dest act) ≠ r 1 ∧ r (dest act) ≠ r 2

def changes (r : Regs) (act : Act) : Predicate := fun i j w =>
  enabled r act ∧ r (dest act) = .ptr i ∧ j ∈ siteFields true ∧ w = r (sender act)

def pending (r : Regs) (ops : List Act) : Predicate := fun i j w =>
  ∃ a ∈ ops, changes r a i j w

def ready (r : Regs) (h : Heap) (act : Act) :=
  enabled r act → ∃ i ∈ h, r (dest act) = .ptr i

theorem write_exec (nil : reg 0 = .nil) (start : ReadsAs reg m.reg)
    (pre : ready reg m.heap act) :
    ∃ n, (write act).exec m = some n ∧ ReadsAs reg n.reg ∧ Edits m.heap n.heap (changes reg act) := by
  have d := start _ (dest_ne act)
  have cards : (write act).exec m =
      if enabled reg act then (clearAll (dest act) (sender act) (siteFields true)).exec m
      else some m := by
    simp only [write,Step.exec,d,start 0 (by decide),start 7 (by decide),
      start 1 (by decide),start 2 (by decide)]
    by_cases a : reg (dest act) = reg 0
    · rw [ite_eq_left a,ite_eq_right (fun h : enabled reg act => h.1 a)]
    rw [ite_eq_right a]
    by_cases b : reg (dest act) = reg 7
    · rw [ite_eq_left b,ite_eq_right (fun h : enabled reg act => h.2.1 b)]
    rw [ite_eq_right b]
    by_cases c : reg (dest act) = reg 1
    · rw [ite_eq_left c,ite_eq_right (fun h : enabled reg act => h.2.2.1 c)]
    rw [ite_eq_right c]
    by_cases e : reg (dest act) = reg 2
    · rw [ite_eq_left e,ite_eq_right (fun h : enabled reg act => h.2.2.2 e)]
    rw [ite_eq_right e,ite_eq_left (show enabled reg act from ⟨a,b,c,e⟩)]
  rw [cards]
  split
  next yes =>
    obtain ⟨i,mem,ptr⟩ := pre yes
    obtain ⟨n,go,same,edit⟩ := clearAll_exec ((start 0 (by decide)).trans nil) mem
      (d.trans ptr) (start _ (sender_ne act)) (dest_ne act) (sender_ne act) (siteFields true)
    refine ⟨_,go,fun j ne => (same _ ne).trans (start _ ne),edit.congr ?_⟩
    intro a j w
    simp [changes,yes,ptr,eq_comm]
  next no =>
    exact ⟨_,rfl,start,Edits.stay _ (by simp [changes,no])⟩

theorem applyAll_runs (nil : reg 0 = .nil) (start : ReadsAs reg m.reg)
    (pre : ∀ act ∈ ops, ready reg m.heap act) :
    ∃ n, (applyAll ops).Runs m n (32 * ops.length + 1) m.size ∧ ReadsAs reg n.reg ∧
      Edits m.heap n.heap (pending reg ops) := by
  induction ops generalizing m with
  | nil => exact ⟨_,(Routine.skip_runs m).mono (by decide) le_rfl,start,Edits.stay _ (by simp [pending])⟩
  | cons a ops ih =>
    obtain ⟨u,ev,kept,one⟩ := write_exec nil start (pre _ List.mem_cons_self)
    have live : ∀ act ∈ ops, ready reg u.heap act := by
      intro j mj yes
      obtain ⟨i,mem,ptr⟩ := pre _ (.tail _ mj) yes
      exact ⟨_,one.keep mem,ptr⟩
    obtain ⟨v,tail,safe,rest⟩ := ih kept live
    have time : (write a).cost ≤ 31 := by simp [write,Step.cost,siteFields,clearAll,clearAt]
    have none : (write a).allocs = 0 := rfl
    have run := (Step.sound _ 0 ev).1
    rw [none,Nat.add_zero] at run
    refine ⟨_,(Routine.seq_runs 0 run tail).mono (by simp only [List.length_cons];omega)
      (max_le le_rfl run.output_size),safe,(one.seq rest).congr ?_⟩
    intro i j w
    simp [pending]

theorem all_commands (a : Act) : a ∈ commands := by
  refine List.mem_flatMap.mpr ⟨a.1,by simp,?_⟩
  rcases a with ⟨i,b⟩
  cases b <;> simp

end CutUndo

end DCH.Unified.Merger.PhysMergerFinal.Finish

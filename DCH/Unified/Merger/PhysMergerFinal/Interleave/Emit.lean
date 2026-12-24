module
public import DCH.Unified.Merger.PhysMergerFinal.Interleave.Slots
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Ordinary
import Mathlib.Tactic

/-! Compose routines which prepend the reversed representation of a
geometric interval. Each routine is charged once, including empty flanks. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Interleave
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Decode (Signal Tape Stacked Grouped Traced)
open Reverse (Entry Sheet Links)
open Refinement (Arena active Extra Whole Mode Roles Contacts Identified description mode)
open Launch (Report oldInner edited family StageWidth BankSize)
open Refresh (Parcel Packet)
open CertRefine.Seed (Contains)
open Probe (Count pos)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g : Heap} {r : Report} {tags : Roles}
  {d t v : Arena} {s : State} {i : Fin 24} {side : Bool}
  {ds : List Signal} {cs : List (List Signal)} {es ys : List Entry} {en : Entry}
  {k limit n : ℕ}
variable {A B bands : List (Band w τ)} {plans : List (Packet w τ)}
  {W : EdgeWindows (oldInner w τ) (discretize (edited w τ) (family w τ))}
  {rs : List (Refine.Report (oldInner w τ) (edited w τ) (family w τ))}
  {p₀ : Packet w τ}

variable {start : List (List Signal)} {P Q : Code} {a c m : ℕ}

def Emits (w : Work root I J K G u b flip p xs h f src out) (τ : Params) (base : Heap)
    (d : Arena) (es : List Entry) (start : List (List Signal)) (P : Code) (k n : ℕ) (cs : List (List Signal))
    (bands : List (Band w τ)) :=
  ∃ t ys, P.Runs d t k (d.size+n) ∧ Moved d t ∧ Live w.data (!b) base t cs (ys ++ es) ∧
    List.Forall₂ (Reverse.Fits τ) bands.reverse ys ∧
    (start.flatten.filterMap Signal.parked).Perm
      (cs.flatten.filterMap Signal.parked ++ ys.filterMap Entry.stationary)

theorem Emits.skip (a : Live w.data (!b) base d cs es) (k n : ℕ) :
    Emits w τ base d es cs (.skip _ _) k n cs [] :=
  ⟨d,[],(Routine.skip_runs d).mono (Nat.zero_le _) (Nat.le_add_right ..),.refl d,a,.nil,by simp⟩

theorem Emits.seq {next : List (List Signal)}
    (first : Emits w τ base d es start P k n cs A)
    (second : ∀ t head, Moved d t → Live w.data (!b) base t cs head →
      Emits w τ base t head cs Q a c next B) :
    Emits w τ base d es start (.seq guard P Q) (k+1+a) (n+c) next (A ++ B) := by
  obtain ⟨u,left,go,move,done,rel,park₁⟩ := first
  obtain ⟨t,right,call,safe,post,aligned,park₂⟩ := second _ _ move done
  have le := go.output_size
  exact ⟨t,right ++ left,(Routine.seq_runs _ go call).mono le_rfl (by omega),move.trans safe,
    by rw [List.append_assoc];exact post,by rw [List.reverse_append];exact List.rel_append aligned rel,
    by rw [List.filterMap_append,←List.append_assoc];exact park₁.trans (park₂.append_right _)⟩

theorem Emits.mono (a : Emits w τ base d es start P k n cs A)
    (lt : k ≤ m) (le : n ≤ c) : Emits w τ base d es start P m c cs A := by
  obtain ⟨t,ys,go,rest⟩ := a
  exact ⟨t,ys,go.mono lt (Nat.add_le_add_left le _),rest⟩

theorem Emits.chunk (a : Live w.data (!b) base d (ds::cs) es)
    (fits : List.Forall₂ (Reverse.Fits τ) A.reverse (entries ds)) :
    Emits w τ base d es (ds::cs) pop 13 0 cs A := by
  obtain ⟨t,go,moved,post⟩ := a.pop
  refine ⟨t,_,go,moved,post,fits,?_⟩
  rw [List.flatten_cons,List.filterMap_append,entries,Reverse.filter_parked]
  exact List.perm_append_comm

theorem Emits.branch (act : Mode → Code)
    (book : Stored d r tags) (nil : saved (active d) (arg 9) = .nil) {mode' : Mode}
    (chosen : mode r tags i = mode')
    (a : Emits w τ base d es start (act mode') k n cs A) :
    Emits w τ base d es start (branch i act) (k+4) n cs A := by
  obtain ⟨t,ys,go,rest⟩ := a
  rw [←chosen] at go
  exact ⟨t,ys,branch_runs book nil act go,rest⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Interleave

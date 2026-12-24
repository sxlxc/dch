module
public import DCH.Unified.Merger.PhysMergerFinal.Interleave.Action
import Mathlib.Tactic

/-! The ascending pass consumes at most one decoded chunk per original
slot. It emits the exact reversed geometric list, including cuts left
behind by retirement. -/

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

theorem slot_runs (known : PlanAt w τ r tags i plans.head?)
    (grouped : Grouped τ W (plans.flatMap Parcel.items) rs cs)
    (book : Stored d r tags) (inc : Contains w.ext base) (live : Live w.data (!b) base d cs es) :
    ∃ next rest bands, Grouped τ W (plans.tail.flatMap Parcel.items) rest next ∧
      Parcel.assemble plans rs = bands ++ Parcel.assemble plans.tail rest ∧
      Emits w τ base d es cs (turn i) 219 8 next bands := by
  cases plans with
  | nil =>
    cases grouped
    exact ⟨[],[],[],.nil,rfl,vacant_runs book live known⟩
  | cons plan plans =>
    change mode r tags i = description plan ∧ Contacts w τ r i plan at known
    obtain ⟨pick,ok⟩ := known
    cases plan with
    | reverse o l u =>
      cases l <;> cases u <;> try contradiction
      cases o with
      | none =>
        exact ⟨cs,rs,[_],grouped,rfl,retired_runs book live pick⟩
      | some z =>
        change Grouped τ W (.previous z :: _) rs cs at grouped
        cases grouped with
        | previous rest => exact ⟨_,_,[_],rest,rfl,previous_runs book live pick⟩
    | probe j west east =>
      change Grouped τ W (.stationary j _ :: _) rs cs at grouped
      cases grouped with
      | scan _ order rest =>
        exact ⟨_,_,_,rest,rfl,probe_runs ok book inc live (Reverse.order_fits order) pick⟩

theorem issued_runs (le : n ≤ 24) (slots : Slots w τ r tags n plans)
    (grouped : Grouped τ W (plans.flatMap Parcel.items) rs cs)
    (book : Stored d r tags) (inc : Contains w.ext base) (live : Live w.data (!b) base d cs es) :
    Emits w τ base d es cs (issued action n le) (220*n) (8*n) [] (Parcel.assemble plans rs) := by
  induction n generalizing plans rs cs d es with
  | zero =>
    have emp : plans = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero slots.len)
    subst plans
    cases grouped
    exact Emits.skip live _ _
  | succ n ih =>
    obtain ⟨ready,tail⟩ := slots.pop le
    obtain ⟨next,rest,bands,remain,eq,first⟩ := slot_runs ready grouped book inc live
    have more (t : Arena) (head : List Entry) (move : Moved d t)
        (post : Live w.data (!b) base t next head) :=
      ih (Nat.le_of_succ_le le) tail remain (book.move move.bank) post
    rw [eq,issued,Nat.mul_succ,Nat.mul_succ,Nat.add_comm (220*n),Nat.add_comm (8*n)]
    exact first.seq more

def program : Code := issued action 24 le_rfl

theorem program_runs (ctx : Refinement.agrees r tags plans)
    (contacts : ∀ i : Fin 24, ∀ h : i.val < plans.length, Contacts w τ r i plans[i.val])
    (grouped : Grouped τ W (plans.flatMap Parcel.items) rs cs)
    (stored : Stored d r tags) (inc : Contains w.ext base)
    (reg : Region d.heap base ((cs.flatten.filterMap Entry.ofSignal).flatMap Entry.ids))
    (live : ∀ e ∈ cs.flatten.filterMap Entry.ofSignal, e.live w.data (!b) d.heap)
    (stack : Stacked d.heap cs) (head : (active d).reg (port 0) = Decode.stackTop cs)
    (empty : saved (active d) (arg 3) = .nil) (nil : saved (active d) (arg 9) = .nil) :
    ∃ t es, program.Runs d t (220*24) (d.size+24*8) ∧ t.base.reg = d.base.reg ∧
      saved (active t) = Function.update (saved (active d)) (arg 3) (Reverse.cur es) ∧
      Sheet w.data (!b) base t.heap es ∧
      List.Forall₂ (Reverse.Fits τ) (Parcel.assemble plans rs).reverse es ∧
      (cs.flatten.filterMap Signal.parked).Perm (es.filterMap Entry.stationary) := by
  have now : Live w.data (!b) base d cs [] := by
    refine ⟨?_,?_,trivial,empty,nil,stack,head,kept grouped⟩
    · rw [cells,List.append_nil];exact reg
    rw [cells,List.append_nil];exact live
  obtain ⟨t,es,run,move,post,fit,parked⟩ :=
    issued_runs le_rfl (.init ctx contacts) grouped stored inc now
  rw [List.append_nil] at post
  exact ⟨t,es,run,move.bank,move.saved post.ptr,post.sheet,fit,parked⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Interleave

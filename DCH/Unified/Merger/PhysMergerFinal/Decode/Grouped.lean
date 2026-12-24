module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Ordered
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Traverse
import Mathlib.Tactic

/-! One chunk per queue entry exposes both extremal site addresses
before the final concatenation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}
open GuardWindowBridge Schedule
variable {e f' : EdgeEquality S T H}
  {js more : List (Job S T H)} {os xs ys : List Op}
  {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
open Mixed.Sweep (Item sites)
variable {items : List (Item S T H)} {ds es : List Signal}
  {done : List SiteData} {prior fresh : List Event} {base frame : Heap}
open DisjointCoreBack
open Mixed.Sweep (added)
variable {x : Data} {t : State} {item : Item S T H}
  {a c k : ℕ} {loc : Point → Loc}
open DCH.Unified.JoinDelete

variable {o u : Signal} {as₀ bs₀ cs₀ : List Signal} {cs : List (List Signal)}
  {l r w : Word} {i₀ i₁ i₂ : Fin R_tp}
variable {i₃ i₄ : Fin R_tp}

inductive Grouped (τ : Params) (W : EdgeWindows S (discretize T H)) :
    List (Item S T H) → List (Report S T H) → List (List Signal) → Prop
  | nil : Grouped τ W [] [] []
  | previous {z : SiteData} {items₀ rs₀ groups}
      (more : Grouped τ W items₀ rs₀ groups) :
      Grouped τ W (.previous z :: items₀) rs₀ ([.prior z] :: groups)
  | scan {j : Job S T H} {m : ℕ} {bs₀ es₀ os₀ gs₀ items₀ rs₀ groups}
      (run : CellTrace W j.a j.d j.state bs₀ es₀) (order : Order τ os₀ bs₀ gs₀)
      (more : Grouped τ W items₀ rs₀ groups) :
      Grouped τ W (.stationary j m :: items₀) ((bs₀,es₀)::rs₀) (gs₀.map Signal.turn :: groups)

theorem Grouped.length (ok : Grouped τ W items rs cs) : cs.length = items.length := by
  induction ok <;> simp_all

theorem Grouped.ordered (ok : Grouped τ W items rs cs) : Ordered τ W items rs cs.reverse.flatten := by
  induction ok with
  | nil => exact .nil
  | previous _ ih =>
    rw [List.reverse_cons,List.flatten_append,List.flatten_singleton]
    exact .previous ih
  | scan run order _ ih =>
    rw [List.reverse_cons,List.flatten_append,List.flatten_singleton]
    exact .scan run order ih

theorem Traced.groups (a : Traced τ W items rs ds) :
    ∃ chunks, (∀ s, decode ds s = some (chunks ++ s)) ∧ Grouped τ W items rs chunks := by
  induction a with
  | nil => exact ⟨[],fun _ => rfl,.nil⟩
  | @previous z _ _ _ _ ih =>
    obtain ⟨cs,go,ok⟩ := ih
    refine ⟨[.prior z]::cs,?_,.previous ok⟩
    intro s
    rw [decode_append,go];rfl
  | @scan j m os fs _ _ _ enc _ _ ih =>
    obtain ⟨cs,go,ok⟩ := ih
    cases enc with
    | @cons _ _ os _ bs es gs _ run ord rest =>
      cases rest
      refine ⟨gs.map Signal.turn::cs,?_,.scan run ord ok⟩
      intro s
      rw [decode_append,go,Option.bind_some,List.nil_append,ord.decode_to]
      rfl

def reduce : Machine := .seq (port 27) (rClear highHead) runTurns

def reduceCost (n : ℕ) := 2 + turnCost n

theorem reduce_runs (trace : Traced τ W items rs ds) (read : Tape s.heap .nil ds)
    (pos : saved s (arg 3) = start ds .nil) (nil : saved s (arg 9) = .nil) (nd : (names ds).Nodup) :
    ∃ t cs, reduce.Runs s t (reduceCost ds.length) s.size ∧ Stacked t.heap cs ∧
      t.reg highHead = stackTop cs ∧ saved t = Function.update (saved s) (arg 3) .nil ∧
      Grouped τ W items rs cs ∧ cs.flatten.Perm (ds.filter keep) ∧
      Away s.heap t.heap ds ∧ t.heap.keys = s.heap.keys \ (ds.filterMap Signal.spare).toFinset := by
  obtain ⟨cs,go,grouped⟩ := trace.groups
  let a := s.put highHead .nil
  have bank : saved a = saved s := funext fun i => Function.update_of_ne (apart _ _) ..
  obtain ⟨t,loop,stack,head,regs,away,keys,perm⟩ := runTurns_runs (s:=a) (cs:=[]) (cs':=cs) read
    ((congrFun bank (arg 3)).trans pos) ((congrFun bank (arg 9)).trans nil) trivial
    (by simp [a,Store.put,stackTop]) (by simpa using nd) (by simpa using go [])
  rw [bank] at regs
  simp only [List.flatten_nil,List.append_nil] at perm away
  refine ⟨t,cs,(Routine.seq_runs _ (rClear_runs s highHead) loop).mono le_rfl (max_le le_rfl le_rfl),
    stack,head,regs,grouped,perm.trans ?_,away,keys⟩
  exact (List.reverse_perm ds).filter keep


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode

module
public import DCH.Unified.Merger.PhysMergerFinal.Interleave.Live
import Mathlib.Tactic

/-! An allocated entry grows the output without touching the remaining
chunks. All report, tag and saved registers except the output link survive. -/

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

structure Moved (d t : Arena) : Prop where
  bank : t.base.reg = d.base.reg
  saved' : ∀ i ≠ arg 3, saved (active t) i = saved (active d) i

theorem Moved.refl (d : Arena) : Moved d d := ⟨rfl,fun _ _ => rfl⟩

theorem Moved.trans (a : Moved d t) (b : Moved t v) : Moved d v :=
  ⟨b.bank.trans a.bank,fun i h => (b.saved' i h).trans (a.saved' i h)⟩

theorem Moved.saved (a : Moved d t) (link : saved (active t) (arg 3) = Reverse.cur es) :
    saved (active t) = Function.update (saved (active d)) (arg 3) (Reverse.cur es) := by
  funext i
  by_cases eq : i = arg 3
  · rw [eq,link,Function.update_self]
  rw [a.saved' i eq,Function.update_of_ne eq]

theorem move_extra {w : Word} (a : Extra x sd d t w en) : Moved d t :=
  ⟨a.bank,fun i h => by rw [a.saved',Function.update_of_ne h]⟩

theorem Live.push (a : Live x sd base d cs es)
    (add : Extra x sd d t (Reverse.cur es) en) :
    Live x sd base t cs (en::es) := by
  have prior : (en :: cells cs es).Perm (cells cs (en::es)) := List.perm_middle.symm
  refine ⟨(add.region.compose a.rows).perm (prior.flatMap_right _),?_,
    ⟨add.link,append_links a add.region.keep⟩,?_,?_,stack_mono a.stack add.region.keep,
    add.cursor.trans a.head,a.kept⟩
  · intro e mem
    rcases List.mem_cons.mp (prior.mem_iff.mpr mem) with rfl|m
    · exact add.live
    apply Reverse.Entry.live_tail (a.body e m)
    intro i mi
    have key : i ∈ d.heap := (a.rows.domain _).mpr (.inl
      (List.mem_flatMap.mpr ⟨_,m,List.mem_of_mem_tail mi⟩))
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp key
    exact (add.region.keep _ _ rd).trans rd.symm
  · rw [add.saved',Function.update_self];rfl
  · rw [(move_extra add).saved' _ (by decide : arg 9 ≠ arg 3),a.nil]

def pop : Code := RegisterMap.program (Decode.drainTurn.toRoutine (port 27)) (Banks.right Whole R_tp)

theorem pop_runs (stack : Stacked d.heap (ds::cs))
    (ptr : (active d).reg (port 0) = Decode.stackTop (ds::cs))
    (nil : saved (active d) (arg 9) = .nil) (nd : (Decode.names (ds ++ cs.flatten)).Nodup) :
    ∃ t, pop.Runs d t 13 d.size ∧ Moved d t ∧ Decode.Edit d.heap t.heap ds ∧
      Tape t.heap (saved (active d) (arg 3)) ds ∧ (active t).reg (port 0) = Decode.stackTop cs ∧
      saved (active t) (arg 3) = Decode.start ds (saved (active d) (arg 3)) ∧ Stacked t.heap cs := by
  obtain ⟨u,go,edit,tape,head,bank,tail⟩ := Decode.drainOne_runs (s:=active d) stack ptr nil nd
  let t := Banks.store d.base.reg u.reg u.heap
  have eq : active t = u := by
    apply (Store.mk.injEq ..).mpr
    exact ⟨funext fun i => Banks.right_reg ..,rfl⟩
  have regs : t.base.reg = d.base.reg := funext fun i => Banks.left_reg ..
  have run := Banks.right_runs (a:=d.base.reg) go
  change pop.Runs (d.base.extend d.extra) t _ _ at run
  rw [Store.extend_base] at run
  refine ⟨t,run,⟨regs,?_⟩,edit,tape,by rw [eq];exact head,?_,tail⟩
  · intro i h
    rw [eq,bank,Function.update_of_ne h]
  rw [eq,bank,Function.update_self]


end DCH.Unified.Merger.PhysMergerFinal.Start.Interleave

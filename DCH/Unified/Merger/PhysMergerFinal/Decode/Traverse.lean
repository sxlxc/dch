module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Turn
import Mathlib.Tactic

/-! One reduction per input record. The invariant separates the unread
part from every finished chunk and accounts exactly for released markers. -/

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

variable {cs' : List (List Signal)}

private theorem reorder (ds es : List Signal) (o : Signal) :
    (ds ++ (o::es)).Perm ((o::ds) ++ es) := by
  simpa only [List.append_assoc,List.singleton_append] using
    ((List.perm_append_comm (l₁:=ds) (l₂:=[o])).append_right es)

theorem shift (ok : step o cs = some cs')
    (nd : (names ((o::ds) ++ cs.flatten)).Nodup) :
    (names (ds ++ cs'.flatten)).Nodup ∧
    names (ds ++ cs'.flatten) ⊆ names ((o::ds) ++ cs.flatten) ∧
    (names (o::cs.flatten)).Disjoint (names ds) := by
  have move := (reorder ds cs.flatten o).map Signal.addr
  have clean := move.nodup_iff.mpr nd
  have dis := clean
  rw [List.map_append,List.nodup_append'] at dis
  have sub : (ds ++ cs'.flatten).Subperm ((o::ds) ++ cs.flatten) := by
    refine ((List.Perm.refl ds).append (reduction ok)).subperm.trans
      (List.Subperm.trans ?_ (reorder ds cs.flatten o).subperm)
    exact List.Subperm.append (List.Subperm.refl _)
      (List.Subperm.append (List.filter_sublist ..).subperm (List.Subperm.refl _))
  obtain ⟨l,perm,part⟩ := List.subperm_iff.mp sub
  have mv := perm.map Signal.addr
  have seq := part.map Signal.addr
  exact ⟨(mv.nodup_iff.mpr nd).sublist seq,fun _ m => mv.subset (seq.subset m),dis.2.2.symm⟩

def runTurns : Machine := repeatWhileNeq cur zero (port 27) (turn.toRoutine (port 27))

def turnCost (n : ℕ) := (turn.cost+2)*n + 1

theorem runTurns_runs (input : Tape s.heap .nil ds)
    (ptr : s.reg cur = start ds .nil) (nil : s.reg zero = .nil)
    (stack : Stacked s.heap cs) (head : s.reg highHead = stackTop cs)
    (nd : (names (ds ++ cs.flatten)).Nodup)
    (ok : decode ds cs = some cs') :
    ∃ t, runTurns.Runs s t (turnCost ds.length) s.size ∧ Stacked t.heap cs' ∧
      t.reg highHead = stackTop cs' ∧ saved t = Function.update (saved s) (arg 3) .nil ∧
      Away s.heap t.heap (ds ++ cs.flatten) ∧
      t.heap.keys = s.heap.keys \ (ds.filterMap Signal.spare).toFinset ∧
      cs'.flatten.Perm (ds.reverse.filter keep ++ cs.flatten) := by
  induction ds generalizing s cs with
  | nil =>
    have e : cs = cs' := Option.some.inj ok
    subst cs'
    have pos : saved s (arg 3) = .nil := ptr
    exact ⟨s,(whileNeq_done (ptr.trans nil.symm)).mono (by simp [turnCost]) le_rfl,
      stack,head,by rw [←pos,Function.update_eq_self],fun _ _ => rfl,by simp,.refl _⟩
  | cons o ds ih =>
    rw [decode] at ok
    cases eq : step o cs with
    | none => simp [eq] at ok
    | some next =>
      rw [eq,Option.bind_some] at ok
      obtain ⟨uniq,sub,sep⟩ := shift (ds:=ds) eq nd
      have distinct : (names (o::cs.flatten)).Nodup := by
        have t := ((reorder ds cs.flatten o).map Signal.addr).nodup_iff.mpr nd
        rw [List.map_append,List.nodup_append'] at t
        exact t.2.1
      obtain ⟨u,go,st,hd,bank,write,domain⟩ := turn_exec stack distinct head nil ptr input.1 eq
      have turnRun : (turn.toRoutine (port 27)).Runs s u turn.cost s.size := (Step.sound _ _ go).1
      have zero' : u.reg zero = .nil := by
        change saved u (arg 9) = _
        rw [bank,Function.update_of_ne (by decide : arg 9 ≠ arg 3)]
        exact nil
      have at_ : u.reg cur = start ds .nil := by
        change saved u (arg 3) = _
        rw [bank,Function.update_self]
      obtain ⟨t,run,post,top,regs,away,keys,perm⟩ :=
        ih (write.move input.2 sep) at_ zero' st hd uniq ok
      have ne : s.reg cur ≠ s.reg zero := by rw [ptr,nil];simp [start]
      refine ⟨t,(whileNeq_step ne turnRun run).mono ?_ ?_,post,top,?_,?_,?_,?_⟩
      · simp [turnCost,Nat.mul_succ];omega
      · have := turnRun.output_size;omega
      · rw [regs,bank,Function.update_idem]
      · have sc : names (o::cs.flatten) ⊆ names ((o::ds) ++ cs.flatten) := by
          intro i m
          exact ((reorder ds cs.flatten o).map _).subset
            (by rw [List.map_append];exact List.mem_append_right _ m)
        exact fun i n => (away.mono sub i n).trans (write.mono sc i n)
      · rw [keys,domain]
        ext i
        cases e : o.spare <;> simp [e,and_assoc]
      rw [List.reverse_cons,List.filter_append,List.append_assoc]
      exact perm.trans ((reduction eq).append_left _)


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode

module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Drain
import Mathlib.Tactic

/-! Append a single chunk to an arbitrary stack, leaving the other chunks
intact. The stack may already contain half jobs or synthetic cuts. -/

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
theorem drainTurn_to (ch : Chunk s.heap w ds) (ptr : s.reg highHead = start ds .nil)
    (nd : (names ds).Nodup)
    (dest : s.reg cur = p) (nil : s.reg zero = .nil) :
    ∃ t, drainTurn.exec s = some t ∧ Edit s.heap t.heap ds ∧ Tape t.heap p ds ∧
      t.reg highHead = w ∧ saved t = Function.update (saved s) (arg 3) (start ds p) := by
  obtain ⟨u,read,hp,bank,head,next,last⟩ := fetch_exec ch ptr
  have nz := ch.ne
  have pos : start ds p = start ds .nil := by cases ds <;> first | contradiction | rfl
  rw [←hp] at ch
  obtain ⟨g,pop,payload,safe⟩ := Chunk.pop (s:=u) ch nd head ((congrFun bank (arg 9)).trans nil)
  obtain ⟨v,go,tape,write⟩ := Tape.link (s:=⟨u.reg,g⟩) payload nd nz last ((congrFun bank (arg 3)).trans dest)
  obtain ⟨t,run,eq,top,regs⟩ := renew_exec ⟨u.reg,v⟩
  have same : t.heap = v := eq
  have out : saved t = Function.update (saved u) (arg 3) (u.reg highHead) := regs
  exact ⟨t,seq_exec read (seq_exec pop (seq_exec go run)),by rw [same,←hp];exact safe.trans write,
    by rw [same];exact tape,top.trans next,by rw [out,bank,head,pos]⟩


theorem drainOne_runs (stack : Stacked s.heap (ds::cs))
    (ptr : s.reg highHead = stackTop (ds::cs))
    (nil : saved s (arg 9) = .nil) (nd : (names (ds ++ cs.flatten)).Nodup) :
    ∃ t, (drainTurn.toRoutine (port 27)).Runs s t 13 s.size ∧ Edit s.heap t.heap ds ∧
      Tape t.heap (saved s (arg 3)) ds ∧ t.reg highHead = stackTop cs ∧
      saved t = Function.update (saved s) (arg 3) (start ds (saved s (arg 3))) ∧ Stacked t.heap cs := by
  rw [names,List.map_append,List.nodup_append'] at nd
  obtain ⟨t,go,edit,tape,top,regs⟩ := drainTurn_to (p:=saved s (arg 3)) stack.1 ptr nd.1 rfl nil
  exact ⟨t,(Step.sound _ _ go).1,edit,tape,top,regs,edit.away.stack stack.2 nd.2.2⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode

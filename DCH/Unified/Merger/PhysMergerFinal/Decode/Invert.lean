module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Link
import Mathlib.Tactic

/-! An inverted pivot supplies the joining row itself. This branch and
the leaf branch use no extra space and release no rows. -/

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

def invert : Cmd :=
  .seq (dropPair highHead) (.seq (.write cur 1 highHead)
    (connect lowHead lowTip cur highTip parentHead))

theorem invert_exec (one : Chunk s.heap p ds) (two : Chunk s.heap w es)
    (nd : (names (ds ++ es)).Nodup) (off : d.addr ∉ names (ds ++ es))
    (rd : s.heap.lookup d.addr = some (d.raw q))
    (first : s.reg highHead = start ds .nil) (tail : s.reg highTip = tip ds)
    (second : s.reg lowHead = start es .nil) (last : s.reg lowTip = tip es)
    (parent : s.reg parentHead = w) (nil : s.reg zero = .nil) (at_ : s.reg cur = .ptr d.addr) :
    ∃ g, invert.exec s = some ⟨s.reg,g⟩ ∧ Chunk g w (es ++ .turn (.invert d)::ds) ∧
      Edit s.heap g (.turn (.invert d)::(ds ++ es)) := by
  let u := Signal.turn (.invert d)
  have part := nd
  rw [names,List.map_append,List.nodup_append'] at part
  rw [names,List.map_append,List.mem_append,not_or] at off
  obtain ⟨a,pop,read,save⟩ := one.pop part.1 first nil
  have ok : Tape a q [u] := ⟨(save.away d.addr off.1).trans rd,trivial⟩
  have unique : (names ([u] ++ ds)).Nodup := List.nodup_cons.mpr ⟨off.1,part.1⟩
  obtain ⟨v,put,line,edit⟩ := Tape.link (s:=⟨s.reg,a⟩) ok (by simp [names]) (by simp)
    (show s.reg cur = tip [u] from at_) first
  have more : Tape v .nil (u::ds) := line.append
    (edit.away.move read (List.nodup_append'.mp (by simpa [names] using unique :
      (names [u] ++ names ds).Nodup)).2.2)
  have dis : (names [u]).Disjoint (names es) := by simpa [u,names,Signal.addr,Op.addr] using off.2
  have nd' : (names (es ++ u::ds)).Nodup := by
    rw [names,List.map_append,List.nodup_append']
    exact ⟨part.2.1,unique,List.disjoint_cons_right.mpr ⟨off.2,part.2.2.symm⟩⟩
  obtain ⟨g,link,post,fin⟩ := Chunk.connect (s:=⟨s.reg,v⟩)
    (edit.away.chunk (save.away.chunk two part.2.2) dis) more nd' (by simp)
    second last (show s.reg cur = start (u::ds) .nil from at_)
    (tail.trans (tip_append (ds:=[u]) one.ne).symm) parent nil
  have sub : names ds ⊆ names (u::(ds ++ es)) := by
    simp only [names,List.map_cons,List.map_append];exact fun _ m => .tail _ (List.mem_append_left _ m)
  have sub' : names [u] ⊆ names (u::(ds ++ es)) := by simp [names]
  have perm : (es ++ u::ds).Perm (u::(ds ++ es)) :=
    (List.perm_append_comm).trans (by simp)
  exact ⟨g,seq_exec pop (seq_exec put link),post,
    ((save.mono sub).trans (edit.mono sub')).trans (fin.mono (perm.map _).subset)⟩

def leaf : Cmd := .seq (.write cur 1 zero) (setPair cur highHead cur)

theorem leaf_exec (rd : s.heap.lookup o.addr = some (o.row q))
    (at_ : s.reg cur = .ptr o.addr) (nil : s.reg zero = .nil) (head : s.reg highHead = w) :
    ∃ g, leaf.exec s = some ⟨s.reg,g⟩ ∧ Chunk g w [o] ∧ Edit s.heap g [o] := by
  have ok : Tape s.heap q [o] := ⟨rd,trivial⟩
  have nd : (names [o]).Nodup := by simp [names]
  obtain ⟨v,put,line,edit⟩ := ok.link nd (by simp) (show s.reg cur = tip [o] from at_) nil
  obtain ⟨g,push,post,fin⟩ := Tape.push (s:=⟨s.reg,v⟩) line nd (by simp)
    (show s.reg cur = start [o] .nil from at_) head (show s.reg cur = tip [o] from at_)
  exact ⟨g,seq_exec put push,post,edit.trans fin⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode

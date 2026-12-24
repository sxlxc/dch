module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Tag
import Mathlib.Tactic

/-! Joining two completed chunks needs no traversal. The high chunk is
linked to the low chunk, and the new tail becomes the low tail. -/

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

def connect (src tail dst last parent : Reg) : Cmd :=
  .seq (dropPair src) (.seq (.write tail 1 dst) (setPair src parent last))

theorem Chunk.connect (one : Chunk s.heap p ds) (two : Tape s.heap .nil es)
    (nd : (names (ds ++ es)).Nodup) (ne : es ≠ [])
    (head : s.reg i₀ = start ds .nil) (tail : s.reg i₁ = tip ds)
    (dst : s.reg i₂ = start es .nil) (last : s.reg i₃ = tip es)
    (head' : s.reg i₄ = w) (nil : s.reg zero = .nil) :
    ∃ g, (Decode.connect i₀ i₁ i₂ i₃ i₄).exec s = some ⟨s.reg,g⟩ ∧
      Chunk g w (ds ++ es) ∧ Edit s.heap g (ds ++ es) := by
  have first := one.ne
  have part := nd
  rw [names,List.map_append,List.nodup_append'] at part
  obtain ⟨u,pop,read,save⟩ := one.pop part.1 head nil
  obtain ⟨v,linked,line,safe⟩ := Tape.join (s:=⟨s.reg,u⟩) read
    (save.away.move two part.2.2) nd first tail dst
  have cur : start (ds ++ es) .nil = start ds .nil := by cases ds with
    | nil => contradiction
    | cons => rfl
  have nz : ds ++ es ≠ [] := by simp [ne]
  obtain ⟨g,put,post,edit⟩ := Tape.push (s:=⟨s.reg,v⟩) line nd nz (head.trans cur.symm)
    head' (last.trans (tip_append ne).symm)
  have sub : names ds ⊆ names (ds ++ es) := by
    rw [names,names,List.map_append];exact fun _ m => List.mem_append_left _ m
  exact ⟨g,seq_exec pop (seq_exec linked put),post,
    ((save.trans safe).mono sub).trans edit⟩

def highHead := port 0
def afterTurn := port 1
def flag := port 2
def kind := port 3
def lowHead := port 4
def highTip := port 5
def parentHead := port 6
def lowTip := port 7

def select : Cmd :=
  .seq (dropPair lowHead) (.seq (connect highHead highTip lowHead lowTip parentHead) (.free cur))

theorem select_exec (one : Chunk s.heap p ds) (two : Chunk s.heap w es)
    (nd : (names (ds ++ es)).Nodup) (off : i ∉ names (ds ++ es)) (live : i ∈ s.heap)
    (first : s.reg highHead = start ds .nil) (tail : s.reg highTip = tip ds)
    (second : s.reg lowHead = start es .nil) (last : s.reg lowTip = tip es)
    (parent : s.reg parentHead = w) (nil : s.reg zero = .nil) (at_ : s.reg cur = .ptr i) :
    ∃ g, select.exec s = some ⟨s.reg,g⟩ ∧ Chunk g w (ds ++ es) ∧
      Away s.heap g (.turn (.select i)::(ds ++ es)) ∧ g.keys = s.heap.keys.erase i := by
  have part := nd
  rw [names,List.map_append,List.nodup_append'] at part
  obtain ⟨u,pop,read,save⟩ := two.pop part.2.1 second nil
  obtain ⟨v,link,line,edit⟩ := Chunk.connect (s:=⟨s.reg,u⟩)
    (save.away.chunk one part.2.2.symm) read nd two.ne first tail second last parent nil
  have sub : names es ⊆ names (ds ++ es) := by
    rw [names,names,List.map_append];exact fun _ m => List.mem_append_right _ m
  have keep := (save.mono sub).trans edit
  have present : i ∈ v := by rw [←Finmap.mem_keys,keep.keys,Finmap.mem_keys];exact live
  have del : (Step.free (F:=10) cur).exec ⟨s.reg,v⟩ = some ⟨s.reg,v.erase i⟩ := by
    simp [Step.exec,at_,present]
  have freed : Away v (v.erase i) [.turn (.select i)] := by
    intro j m
    exact Finmap.lookup_erase_ne (fun eq => m (eq ▸ List.mem_cons_self))
  refine ⟨v.erase i,seq_exec pop (seq_exec link del),freed.chunk line ?_,?_,?_⟩
  · simpa [names,Signal.addr,Op.addr] using off
  · intro j m
    rw [names,List.map_cons,List.mem_cons,not_or] at m
    exact (Finmap.lookup_erase_ne m.1).trans (keep.away j m.2)
  rw [Finmap.keys_erase,keep.keys]


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode

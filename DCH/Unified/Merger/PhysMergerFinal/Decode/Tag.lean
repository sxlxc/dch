module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Chain
import Mathlib.Tactic

/-! Stack push and pop only touch the unused link words in one row.
Chunk concatenation changes the last link exactly once. -/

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

abbrev Cmd := Step R_tp 10
abbrev Reg := Fin R_tp

def setPair (n a b : Reg) : Cmd :=
  .seq (.write n 8 a) (.write n 9 b)

def zero := slot (arg 9)
def cur := slot (arg 3)
def dropPair (n : Reg) : Cmd := setPair n zero zero

theorem Chunk.pop (ch : Chunk s.heap w ds) (nd : (names ds).Nodup)
    (pos : s.reg i₀ = start ds .nil) (nil : s.reg zero = .nil) :
    ∃ g, (dropPair i₀).exec s = some ⟨s.reg,g⟩ ∧ Tape g .nil ds ∧ Edit s.heap g ds := by
  cases ds with
  | nil => exact ch.elim
  | cons o ds =>
    obtain ⟨rd,body⟩ := ch
    have mod := Edit.write (ds:=o::ds) List.mem_cons_self (Finmap.mem_of_lookup_eq_some rd)
      (o.row (start ds .nil))
    refine ⟨_,?_,⟨Finmap.lookup_insert _,body.move ?_⟩,mod⟩
    · change s.reg i₀ = .ptr o.addr at pos
      simp [dropPair,setPair,Step.exec,pos,rd,nil,Signal.untag]
    exact fun _ m => Finmap.lookup_insert_of_ne _ (fun eq => (List.nodup_cons.mp nd).1 (eq ▸ m))

theorem Tape.push (line : Tape s.heap .nil ds) (nd : (names ds).Nodup)
    (ne : ds ≠ []) (pos : s.reg i₀ = start ds .nil)
    (head : s.reg i₁ = w) (end_ : s.reg i₂ = tip ds) :
    ∃ g, (setPair i₀ i₁ i₂).exec s = some ⟨s.reg,g⟩ ∧ Chunk g w ds ∧ Edit s.heap g ds := by
  cases ds with
  | nil => contradiction
  | cons o ds =>
    obtain ⟨rd,body⟩ := line
    have mod := Edit.write (ds:=o::ds) List.mem_cons_self (Finmap.mem_of_lookup_eq_some rd)
      (tag o (start ds .nil) w (tip (o::ds)))
    refine ⟨_,?_,⟨Finmap.lookup_insert _,body.move ?_⟩,mod⟩
    · change s.reg i₀ = .ptr o.addr at pos
      simp [setPair,Step.exec,pos,rd,head,end_,tag]
    exact fun _ m => Finmap.lookup_insert_of_ne _ (fun eq => (List.nodup_cons.mp nd).1 (eq ▸ m))

theorem Tape.join (left : Tape s.heap .nil ds) (right : Tape s.heap p es)
    (nd : (names (ds ++ es)).Nodup) (ne : ds ≠ [])
    (tail : s.reg i₀ = tip ds) (target : s.reg i₁ = start es p) :
    ∃ g, (Step.write i₀ 1 i₁).exec s = some ⟨s.reg,g⟩ ∧ Tape g p (ds ++ es) ∧ Edit s.heap g ds := by
  rw [names,List.map_append,List.nodup_append'] at nd
  obtain ⟨g,go,line,edit⟩ := left.link nd.1 ne tail target
  exact ⟨g,go,line.append (edit.away.move right nd.2.2),edit⟩

theorem seq_exec {A B : Cmd} (go : A.exec s = some t) (go' : B.exec t = some v) :
    (Step.seq A B).exec s = some v := by rw [Step.exec,go,Option.bind_some,go']

theorem Away.chunk (a : Away g h ds) (r : Chunk g p es)
    (dis : (names ds).Disjoint (names es)) : Chunk h p es := by
  cases es with
  | nil => exact r
  | cons o es =>
    exact ⟨(a _ (fun m => dis m List.mem_cons_self)).trans r.1,
      a.move r.2 (fun _ m n => dis m (.tail _ n))⟩

theorem Edit.mono (a : Edit g h ds) (inc : names ds ⊆ names es) : Edit g h es :=
  ⟨a.away.mono inc,a.keys⟩

theorem Edit.trans (a : Edit g h ds) (b : Edit h f ds) : Edit g f ds :=
  ⟨fun _ m => (b.away _ m).trans (a.away _ m),b.keys.trans a.keys⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode

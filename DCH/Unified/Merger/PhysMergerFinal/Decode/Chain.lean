module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Tape
import Mathlib.Tactic

/-! The decoder borrows words eight and nine of the first row of each
chunk for the stack link and the last address. Each pointer update is
local to one disjoint chunk. -/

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

def tip (xs : List Signal) : Word := start xs.reverse .nil

theorem tip_append (ne : es ≠ []) : tip (ds ++ es) = tip es := by
  rw [tip,List.reverse_append,tip]
  have nz : es.reverse ≠ [] := by simpa
  cases e : es.reverse with
  | nil => exact (nz e).elim
  | cons => rfl

def stackTop : List (List Signal) → Word
  | [] => .nil
  | as₀::_ => start as₀ .nil

def tag (o : Signal) (p q r : Word) : Row :=
  Function.update (Function.update (o.row p) 8 q) 9 r

def Chunk (g : Heap) (w : Word) : List Signal → Prop
  | [] => False
  | o :: ds => g.lookup o.addr = some (tag o (start ds .nil) w (tip (o::ds))) ∧ Tape g .nil ds

def Stacked (g : Heap) : List (List Signal) → Prop
  | [] => True
  | ds :: cs => Chunk g (stackTop cs) ds ∧ Stacked g cs

theorem Chunk.ne (a : Chunk g w ds) : ds ≠ [] := by rintro rfl;exact a

theorem Signal.relink (o : Signal) (p q : Word) :
    Function.update (o.row p) 1 q = o.row q := by
  funext i
  cases o with
  | prior => fin_cases i <;> rfl
  | turn x => cases x <;> fin_cases i <;> rfl

theorem Signal.untag (o : Signal) (p q r : Word) :
    Function.update (Function.update (tag o p q r) 8 .nil) 9 .nil = o.row p := by
  funext i
  cases o with
  | prior => fin_cases i <;> rfl
  | turn x => cases x <;> fin_cases i <;> rfl

abbrev names (ds : List Signal) := ds.map Signal.addr

def Away (g h : Heap) (ds : List Signal) :=
  ∀ i ∉ names ds, h.lookup i = g.lookup i

structure Edit (g h : Heap) (ds : List Signal) : Prop where
  away : Away g h ds
  keys : h.keys = g.keys

theorem Away.move (a : Away g h ds) (r : Tape g p es) (d : (names ds).Disjoint (names es)) :
    Tape h p es := r.move (fun _ m => a _ (fun n => d n m))

theorem Away.stack (a : Away g h ds) (r : Stacked g cs) (d : (names ds).Disjoint (names cs.flatten)) :
    Stacked h cs := by
  induction cs with
  | nil => trivial
  | cons xs cs ih =>
    rw [List.flatten_cons,names,names,List.map_append,List.disjoint_append_right] at d
    refine ⟨?_,ih r.2 d.2⟩
    cases xs with
    | nil => exact r.1
    | cons o os =>
      exact ⟨(a _ (fun m => d.1 m List.mem_cons_self)).trans r.1.1,
        a.move r.1.2 (fun _ m n => d.1 m (.tail _ n))⟩

theorem Away.mono (a : Away g h ds) (inc : names ds ⊆ names es) : Away g h es :=
  fun _ m => a _ (mt (fun n => inc n) m)

theorem Edit.join (a : Edit g h ds) (b : Edit h f es) : Edit g f (ds ++ es) := by
  refine ⟨?_,b.keys.trans a.keys⟩
  intro i m
  rw [names,List.map_append,List.mem_append,not_or] at m
  exact (b.away _ m.2).trans (a.away _ m.1)

theorem Edit.write {i : ℕ} (inside : i ∈ names ds) (hit : i ∈ g) (row : Row) :
    Edit g (g.insert i row) ds := by
  refine ⟨fun j m => Finmap.lookup_insert_of_ne _ (show j ≠ i from fun eq => m (eq ▸ inside)),?_⟩
  ext j
  rw [Finmap.mem_keys,Finmap.mem_keys,Finmap.mem_insert]
  exact ⟨fun h => h.elim (fun eq => eq ▸ hit) id,Or.inr⟩

theorem Tape.link (tape : Tape s.heap p ds) (nd : (names ds).Nodup)
    (ne : ds ≠ []) (tail : s.reg i₀ = tip ds) (target : s.reg i₁ = q) :
    ∃ g, (Step.write i₀ 1 i₁).exec s = some ⟨s.reg,g⟩ ∧ Tape g q ds ∧ Edit s.heap g ds := by
  induction ds with
  | nil => contradiction
  | cons o os ih =>
    obtain ⟨rd,read⟩ := tape
    rcases os with _ | ⟨a,as⟩
    · refine ⟨s.heap.insert o.addr (o.row q),?_,⟨Finmap.lookup_insert _,trivial⟩,
        Edit.write List.mem_cons_self (Finmap.mem_of_lookup_eq_some rd) _⟩
      change s.reg i₀ = .ptr o.addr at tail
      simp [Step.exec,tail,rd,target,Signal.relink]
    have eq : tip (o::a::as) = tip (a::as) :=
      tip_append (ds:=[o]) (by simp)
    have dis := List.nodup_cons.mp nd
    obtain ⟨g,run,post,edit⟩ := ih read dis.2 (by simp) (tail.trans eq)
    refine ⟨g,run,⟨(edit.away _ dis.1).trans rd,post⟩,
      edit.away.mono (fun _ m => .tail _ m),edit.keys⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode

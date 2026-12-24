module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Output
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Agreement
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Fixed
import Mathlib.Tactic

/-! Recover the original four locators from their divider. The same physical output can carry an arbitrary fixed choice of ghost search parameters throughout a perturbation filter. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Reverse (Entry Sheet Links Fits EventAt)
open Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g g' : Heap} {east : Bool} {s t v : State}
  {es ys : List Entry} {en : Entry} {events old news : List Event} {item : Event}
  {q : Exact.Query} {j : BandJob} {z : BoundRec}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {e : EventAt w τ}
variable {marks rest : List (Bool × EventAt w τ)} {change : Bool → Update.Query}
  {r : TieBookWrapper.Row} {i : ℕ}

open Refinement (rack)
variable {div box : Heap} {σ : Params} {en' : EventAt w σ}
  {back : Bool} {next : Exact.Query} {more : List (Bool × EventAt w σ)}
  {other : List (SiteBand (oldInner w σ) (edited w σ) (family w σ))}

theorem same_query (a : Found w τ east e q) (b' : Found w σ back en' next)
    (eq : divider q = divider next) : q = next := by
  have left {i j : Loc} := Refresh.same_cache (i:=i) (j:=j) (w.post.lanes (!b))
  have right {i j : Loc} := Refresh.same_cache (i:=i) (j:=j) (w.post.lanes b)
  suffices q.a = next.a ∧ q.b = next.b ∧ q.c = next.c ∧ q.d = next.d by
    cases q;cases next;simp only [Exact.Query.mk.injEq];exact this
  exact ⟨left a.first.1 b'.first.1 (congrFun eq 1),left a.first.2 b'.first.2 (congrFun eq 2),
    right a.second.1 b'.second.1 (congrFun eq 3),right a.second.2 b'.second.2 (congrFun eq 4)⟩

theorem same_separator (a : Found w τ east e q) (b' : Found w σ back en' next)
    (eq : divider q = divider next) : separator q = separator next :=
  congrArg separator (same_query a b' eq)

theorem same_stamps (a : List.Forall₂ (Stamped w τ div) marks events)
    (c : List.Forall₂ (Stamped w σ div) more news)
    (rows : events.Forall₂ SameRow news) : marks.Forall₂ (Stamped w τ div) news := by
  induction rows generalizing marks more with
  | nil => cases a; exact .nil
  | @cons x y _ _ same _ ih =>
    cases a with
    | @cons pt _ _ _ src tail =>
    cases c with
    | @cons pt' _ _ _ dst tail' =>
    obtain ⟨q,ok,row,_,read⟩ := src
    obtain ⟨r,test,_,key,read'⟩ := dst
    rw [same.1,same.2] at row
    rw [same.2] at read
    have eq := Option.some.inj (read'.symm.trans read)
    exact .cons ⟨q,ok,row,key.trans (same_separator test ok eq),read⟩ (ih tail tail')

theorem stamp_mem (a : List.Forall₂ (Stamped w τ div) marks events) (m : item ∈ events) :
    ∃ pt ∈ marks, Stamped w τ div pt item := by
  induction a with
  | nil => contradiction
  | cons x _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self,x⟩
    obtain ⟨p,mem,ok⟩ := ih m
    exact ⟨p,.tail _ mem,ok⟩

theorem Output.stamp (a : Output w τ s v es bands events div) (m : item ∈ events) :
    ∃ pt : Mark w τ, (pt ∈ bands.reverse.flatMap ends ∨ Outer w τ pt.1 pt.2) ∧
      Stamped w τ div pt item := by
  obtain ⟨right,left,east,west,ordered⟩ := a.ordered
  obtain ⟨pt,mem,row⟩ := stamp_mem ordered m
  refine ⟨pt,?_,row⟩
  simp only [List.mem_append] at mem
  rcases mem with (m|m)|m
  · right;rw [(east.2 pt m).1];exact (east.2 pt m).2
  · exact .inl m
  right;rw [(west.2 pt m).1];exact (west.2 pt m).2

theorem Output.readable (a : Output w τ s v es bands events div) : Readable v.heap events := by
  intro pre item post eq
  have m : item ∈ events := by rw [eq];simp
  obtain ⟨_,_,_,_,row,_⟩ := a.stamp m
  refine ⟨a.log.live _ m,?_,a.log.links _ _ _ eq⟩
  rw [row];rfl

theorem Output.boxes (a : Output w τ s v es bands events div) : Contains div v.heap :=
  fun _ _ rd => a.sheet.rows.keep _ _ ((swapSplit a.storage).read (a.split.read rd))

theorem Output.identify (a : Output w τ s v es bands events div)
    (c : Output w σ s v ys other news box) : Output w τ s v es bands news box := by
  obtain ⟨hp,eq,rows⟩ := agreement a.readable c.readable (a.head.symm.trans c.head)
  have boxes := same_subheap a.boxes c.boxes (by rw [a.keys,c.keys,eq])
  subst box
  have base : rack w events div = rack w news div := by rw [rack,rack,hp]
  obtain ⟨r,l,east,west,one⟩ := a.ordered
  obtain ⟨_,_,_,_,two⟩ := c.ordered
  exact ⟨a.bank,c.log,c.head,c.split,c.keys,c.separate,c.storage,base ▸ a.sheet,
    r,l,east,west,same_stamps one two rows⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket

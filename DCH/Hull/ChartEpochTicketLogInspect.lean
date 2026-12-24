module

public import DCH.Hull.ChartEpochTicketCleanStamp
public import DCH.Hull.ChartSlotArchiveLogInspect
import Mathlib.Tactic

/-! A ticket and rank lookup chooses the reclaiming branch before mutation. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

variable {scope : Option (Finset ℕ)}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


variable {cmd : SCall} {cs : List SCall} {links : Buckets.Lines.Links}
  {G : Driver K} {Y : Bank W} {idx : IndexState hp}

open Buckets (Fleet)
open IntervalTree.BucketMemory.Native (Joint Aligned Transition roomPeak roomCost)
open IntervalTree.BucketMemory (Valid Distinct)
variable {c : Config} {i l : ℕ} {f g : Fleet} {k : Rows 6} {r : Driver.Row}

open Buckets.Lines (Restored SeparateAt Returned Intact)
open BucketMemory.Native.Historical (Preserves)
variable {td : TicketTree.Directory} {xs : List ℕ}
  {w book z newBook outer inner : Rows 6}
  {H M : Rows 9} {mate next : ℕ→ℕ} {fb : Option FallbackRow} {A : ArchiveRows}
open JoinDelete (inputsAt)
variable {dir : JoinDelete.Physical.Directory} {table : Slot.Table (epochHeight j)}
  {ids : List ℕ} {x : Rows 6} {name : Point → ℕ}

open Slot.Primary
theorem carried {a b c : Bench} (ab : Retained a b) (bc : Retained b c) : Retained a c :=
  ⟨bc.same.trans ab.same,bc.top.trans ab.top,bc.bottom.trans ab.bottom,bc.number.trans ab.number⟩

namespace Bank
variable (R : Bank W)

def inspect : Routine (9+K) 6 :=
  .seq (port 0) W.lookup (.seq (port 0) (fetch W).code
    (.seq (port 0) (RegisterMap.program Owner.classify R.route) ((recover K).code (port 0))))

theorem port_six (s : Memory K 6) (u : Bench) : (R.save s u).reg (port 6)=s.reg (port 6) := by
  apply RegisterMap.outside
  intro i
  change R.wire i≠port 6
  unfold wire
  split_ifs <;> first | exact slot_ne _ _ | simp [port]

theorem classify_runs {n l : ℕ} (go : Owner.classify.Runs (R.gather s) full n l) :
    (RegisterMap.program Owner.classify R.route).Runs s (R.save s full) n l := by
  have run := RegisterMap.runs Owner.classify R.route s.reg go
  unfold gather at run
  rw [RegisterMap.store_gather] at run
  exact run

def check (s : Memory K 6) (i : Fin 39) := s.extra (R.saved i)

end Bank

set_option maxRecDepth 4096 in
theorem Bank.Staged.inspect_runs {keep : BlockImage j → Prop}
    (prior : Y.Staged a ⟨s.extra,h⟩ c f scope A keep) (eq : s.heap=h ∪ frame)
    (dis : h.Disjoint frame) (arg : Argument s p) (big : 256≤j) (live : p∈a.data.live) :
    ∃r,Y.inspect.Runs s r (TicketTree.issueRate*(j+1)+8*j+52) s.size ∧
      r.heap=s.heap ∧ Argument r p ∧ Y.Staged a ⟨r.extra,h⟩ c f scope A keep ∧
      (∀i,(∀l,Y.saved l≠i) → W.Outside i → i≠W.header.live → i≠W.header.points →
        i≠W.header.arena → r.extra i=s.extra i) ∧
      (Y.check r 9=Y.check r 3 ↔ ¬Visible a p live) ∧
      (Visible a p live → (Y.check r 2=Y.check r 8 ↔ Owner.rankZero a p live)) := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,old,guard_,fleet,trees⟩ := prior
  obtain ⟨u,read_,same,ready,regs,ptr,_,l,mem,coord,saved_⟩ :=
    W.lookup_runs s eq dis entry p live arg
  have held : W.Preserved s (loaded W u) := by
    intro i out _ _ _
    rw [extra_loaded];exact regs i out
  have steady : Epoch.Registry.Uptake h h v.live v.live td td :=
    ⟨fun _ _ hx hy => ⟨rfl,hx,hy⟩,fun _ hit => ⟨hit,rfl,fun row rd => ⟨row,rd,rfl⟩⟩⟩
  have moved := old.move (Y.retain held h) (same.trans eq) steady
  have input : (Y.gather (loaded W u)).reg 38=.ptr l := by
    change (loaded W u).reg (port 4)=.ptr l
    simp only [loaded,Store.put,Function.update_self,saved_]
  obtain ⟨full,choose,heap,stable,miss,bottom⟩ :=
    Owner.classify_runs a p big live moved ready.indexed.unique mem coord input
  have lift_ := Y.classify_runs choose
  let t := Y.save (loaded W u) full
  have here : t.heap=s.heap := heap.trans same
  let i := addr (TicketTree.target a p live).val.1
  obtain ⟨member,value⟩ := ready.indexed.names.hit p live
  obtain ⟨row,rd,x₀,y₀,_⟩ := ready.mounted.roster.rows i member
  change v.values i=p at value
  rw [value] at x₀ y₀
  have six : t.reg (port 6)=.ptr i := (Y.port_six _ _).trans ptr
  obtain ⟨q,load_,after,ext,located⟩ :=
    recover_runs (p:=p) t (here.trans eq) ⟨i,six,row,rd,x₀,y₀⟩
  have run := Routine.seq_runs (port 0) read_ (Routine.seq_runs (port 0) (fetch_runs W u)
    (Routine.seq_runs (port 0) lift_ load_))
  have private_ (z : Fin 39) (x : z≠0) (y : z≠1) (p : z≠38) :
      Y.check q z=full.reg z := by
    rw [Bank.check,ext]
    exact Y.save_private _ x y p
  refine ⟨q,run.mono (by omega) ?_,after.trans here,located.argument,?_,?_,?_,?_⟩
  · have size := read_.output_size
    have lt : t.size≤u.size := lift_.output_size
    change max s.size (max u.size (max u.size t.size))≤_
    omega
  · have keep_ := carried (carried (Y.retain held h) stable) (Y.save_retained (loaded W u) full h)
    have held_ := old.move keep_ (frame:=∅) (by simp [view,RegisterMap.gather]) steady
    have level : Header.Level (full.reg 5) j := by
      have change₅ : full.reg 5=(Y.gather (loaded W u)).reg 5 := congrFun stable.same 0
      rw [change₅]
      exact level_of_layout moved.ranks.layout
    have ready' : W.Entry a v addr td a.book ⟨(loaded W u).extra,h⟩ scope := by
      rw [extra_loaded];exact ready
    rw [ext]
    exact ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,Y.entry ready' level,held_,guard_,fleet,trees⟩
  · intro z off out _ _ _
    rw [ext]
    exact (Y.save_kept _ off).trans ((congrFun (extra_loaded W u) z).trans (regs z out))
  · rw [private_ 9 (by decide) (by decide) (by decide),private_ 3 (by decide) (by decide) (by decide)]
    exact miss
  intro h
  rw [private_ 2 (by decide) (by decide) (by decide),private_ 8 (by decide) (by decide) (by decide)]
  exact bottom h

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller

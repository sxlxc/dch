module

public import DCH.Hull.ChartBucketFitStart
import Mathlib.Tactic

/-! A complete next endpoint from a genuinely empty chart. The first
physical program supplies both directory pointers, ownership of both
arenas and the proof of available capacity. The third endpoint may be
a duplicate, an interior insertion or either new extreme. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {p : Cell} {e : Entry}
variable {w : Word}
open Merger.Physical.BridgeCode (Script Atom ops)
variable {N M : ℕ}
variable {xx yy : Child} {lo_ hi_ p : ℕ} {rep : Sentinels.Symbolic.Report} {ids : List ℕ} {ticket : Point→ℕ}

local notation "ρ" => NavigationRoute.port
def fromEmpty : WideProg := .seq (port 46) (create.bank 16) (.seq (port 46) (handoff.code (port 46)) execute)

theorem room (large : 256≤c.exponent) (epoch : Epoch) (rep : Sentinels.Symbolic.Report) :
    (initialRoot epoch rep).2.arity<2*degree c.exponent := by
  have log : 8≤Nat.log 2 c.exponent := Nat.le_log_of_pow_le (by decide) large
  have lower : 2≤degree c.exponent := (show 2^1≤2^(degreeLog c.exponent) from Nat.pow_le_pow_right (by decide)
    (show 1≤degreeLog c.exponent by unfold degreeLog;omega))
  change 2<2*degree c.exponent
  omega

theorem fromEmpty_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (s : Full) (e : Fin 16→Word) (old : Archive c s.heap m epoch q fb)
    (empty : epoch.tree.root=.empty) (blank : c.pages=∅)
    (logical : Stream.Legal c epoch ids ticket [rep]) (large : 256≤c.exponent)
    (lo : s.reg (ρ 1)=.ptr i) (hi : s.reg (ρ 15)=.ptr j)
    (lower : SideAt fb c.tag q i (.key (Key.named c.tag rep.lo)))
    (upper : SideAt fb c.tag q j (.key (Key.named c.tag rep.hi)))
    (x : Leaf) (input : SideAt fb c.tag q n (.key (Key.named c.tag x))) (query : e 0=.ptr n) :
    ∃out mid fleet post b y a,
      let before := Stream.inserted mid epoch [rep]
      fromEmpty.Runs (s.extend e) out (41435+budget N M mid before x)
        (s.size+130+31*keyTime mid before x) ∧
      out.reg (port 0)=post.root ∧
      Done mid post fleet b before fb x q (initialRoot epoch rep) y a out.heap (out.reg (port 1)) ∧
      Continuation c post q q fb ∧ post.potential b (Split.inserted mid before x)≤c.potential m epoch := by
  obtain ⟨first,mid,fleet,layout_,build,root_,ready,next,live,cost,_⟩ :=
    first_runs (small s) old empty blank logical lo hi lower upper
  let v := RegisterMap.store (Fin.natAddEmb PageKeyMachine.Width) s.reg first
  have start_ : create.Runs s v 41425 (s.size+86) := by
    have mapped := RegisterMap.runs First.program (Fin.natAddEmb PageKeyMachine.Width) s.reg build
    unfold small at mapped;rw [RegisterMap.store_gather] at mapped;exact mapped
  have inside (j) : v.reg (ρ j)=first.reg j := RegisterMap.inside _ s.reg first.reg j
  obtain ⟨u,f,move,heap,page,side,key,_⟩ := handoff_runs v e
  have actual : u.heap=first.heap := heap
  rw [←actual] at ready
  let before := Stream.inserted mid epoch [rep]
  have eq := First.inserted_eq empty (next.logical _ _ _ _ logical)
  have fresh : ¬mid.active (before.tree.fresh+1) := by
    intro active
    have bound := live _ active
    unfold before at bound;rw [eq] at bound
    change epoch.tree.fresh+3+1<epoch.tree.fresh+3 at bound
    omega
  have cached : Cached before.tree.extents 1 (initialRoot epoch rep) := by
    unfold before;rw [eq];exact initialCached epoch rep
  have size : 256≤mid.exponent := by rw [next.exponent];exact large
  have selected : SideAt fb mid.tag q n (.key (Key.named mid.tag x)) := by rw [next.tag];exact input
  obtain ⟨out,post,b,y,a,call,ptr,done⟩ :=
    execute_runs limit compareTime ready f cached (room size _ _) fresh selected (key.trans query)
      (page.trans ((inside 0).trans root_)) (side.trans (inside 1))
  have both := Routine.seq_runs (port 46) (create.bank_runs e start_) (Routine.seq_runs (port 46) move call)
  have cap := start_.output_size
  have eqSize : u.size=v.size := congrArg (fun h => h.keys.card) heap
  exact ⟨out,mid,fleet,post,b,y,a,both.mono (by omega) (by unfold space;omega),ptr,done,
    next.trans done.resume,done.potential.trans cost⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
